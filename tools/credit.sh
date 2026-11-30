#!/usr/bin/env bash
# Tells the site that pull request $1 was merged. Run only by the trusted verdict workflow (never on PR code).
# It reads the pull request with the workflow's own GitHub token and sends it with an OIDC token that proves to the
# site where the request comes from, so the site needs no GitHub API call of its own (anonymous calls are rate-limited).
set -euo pipefail
PR="$1"
# An API, payload or authentication error can exit early under set -e.
# Keep the PR retryable on every nonterminal exit.
tmp_src=""
trap 'rc=$?; rm -f -- "${tmp_src:-}"; if (( rc != 0 )); then echo "$PR" >> "${CREDIT_RETRY_FILE:-/dev/null}"; fi' EXIT
SITE="${OMA_SITE:-https://lefttosolve.com}"
# The caller may pass the pull request it already read (CREDIT_PR) and the merge commit it just made (MERGE_SHA):
# then no API call is needed here (the GitHub API budget is shared by every job of the repository).
if [[ -n ${CREDIT_EXPECT_HEAD:-}${CREDIT_EXPECT_MERGE:-} ]]; then
  # Recover only the merge that the atomic writer published. GitHub may
  # still show an open PR or a synthetic merge SHA while processing the push.
  pr=$(gh api "repos/$REPO/pulls/$PR")
  jq -e --argjson number "$PR" --arg head "$CREDIT_EXPECT_HEAD" --arg sha "$CREDIT_EXPECT_MERGE" \
    '.number == $number and .merged == true and .base.ref == "main" and
     .head.sha == $head and .merge_commit_sha == $sha and .changed_files == 1' \
    <<< "$pr" >/dev/null || exit 1
elif [ -n "${CREDIT_PR:-}" ] && [ -s "${CREDIT_PR}" ] && [ -n "${MERGE_SHA:-}" ]; then
  pr=$(jq --arg sha "$MERGE_SHA" '.merged = true | .merge_commit_sha = $sha' "$CREDIT_PR")
else
  # right after a merge through GraphQL (gh pr merge) the REST API can still say merged=false for a few seconds, and
  # the site then refuses the credit (not_merged): wait for GitHub to agree, then send
  for TRY in 1 2 3; do
    pr=$(gh api "repos/$REPO/pulls/$PR") || pr=""
    [ "$(printf '%s' "$pr" | jq -r '.merged // false' 2>/dev/null)" = true ] && break
    sleep 4
  done
  [ -n "$pr" ] || exit 1
fi
# the caller may pass the file list it already fetched for this same pull request (saves an API call)
if [ -n "${CREDIT_FILES:-}" ] && [ -s "${CREDIT_FILES}" ]; then files=$(cat "$CREDIT_FILES"); else files=$(gh api "repos/$REPO/pulls/$PR/files"); fi
# Supply the exact merged source on the trusted OIDC path when available locally (passed by credit_retries.py or
# already present at merge_commit_sha in base/), so /api/verdict skips unauthenticated raw.githubusercontent.com reads.
src_file=""
src_re='^(proofs|reductions)/[A-Za-z0-9_.'\''-]+\.lean$'
IFS=$'\t' read -r fpath fstatus < <(jq -r 'if length == 1 then "\(.[0].filename // "")\t\(.[0].status // "")" else "" end' <<< "$files" 2>/dev/null || true)
if [[ "$fstatus" == added && "$fpath" =~ $src_re ]]; then
  if [[ -n "${CREDIT_SOURCE_FILE:-}" && -r "${CREDIT_SOURCE_FILE}" ]]; then
    sz=$(wc -c < "$CREDIT_SOURCE_FILE" 2>/dev/null || echo 0)
    if [[ "$sz" =~ ^[0-9]+$ ]] && (( sz > 0 && sz <= 512000 )); then src_file="$CREDIT_SOURCE_FILE"; fi
  else
    msha=$(jq -r '.merge_commit_sha // ""' <<< "$pr" 2>/dev/null || true)
    if [[ "$msha" =~ ^[0-9a-f]{40}$ && -d base ]] && git -C base cat-file -e "$msha:$fpath" 2>/dev/null; then
      sz=$(git -C base cat-file -s "$msha:$fpath" 2>/dev/null || echo 0)
      if [[ "$sz" =~ ^[0-9]+$ ]] && (( sz > 0 && sz <= 512000 )); then
        tmp_src=$(mktemp "${TMPDIR:-/tmp}/credit-src.XXXXXX")
        if git -C base cat-file blob "$msha:$fpath" > "$tmp_src" 2>/dev/null && [ -s "$tmp_src" ]; then
          src_file="$tmp_src"
        else
          rm -f -- "$tmp_src"; tmp_src=""
        fi
      fi
    fi
  fi
fi
# The credit ledger (lib/ledgercore.ts): one line per merged pull request in $LEDGER_FILE (set by the merger, which
# posts the lines to the site's /api/ledger), so the credit shows even if the site's database loses it. Never in the
# way of the credit itself.
if [ -n "${LEDGER_FILE:-}" ]; then
  { printf '%s' "$pr" > ledger_pr.json && printf '%s' "$files" > ledger_files.json \
    && CREDIT_SOURCE_FILE="$src_file" timeout 40 python3 -I "$(dirname "$0")/ledger_entry.py" ledger_pr.json ledger_files.json; } >/dev/null 2>&1 || true
fi
oidc="${CREDIT_OIDC:-}"
if [ -z "$oidc" ] && [ -n "${ACTIONS_ID_TOKEN_REQUEST_URL:-}" ]; then
  oidc=$(curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -r '.value // ""')
fi
if [ -z "$src_file" ] || ! jq -n --argjson pr "$pr" --argjson files "$files" --arg oidc "$oidc" --rawfile source "$src_file" '{
  pr: $pr.number, oidc: $oidc, merged: $pr.merged, base: $pr.base.ref, handle: $pr.user.login, body: ($pr.body // ""),
  mergeSha: $pr.merge_commit_sha, url: $pr.html_url, openedAt: ($pr.created_at // null), files: [$files[] | {filename, status}],
  source: $source
}' > credit.json 2>/dev/null; then
  jq -n --argjson pr "$pr" --argjson files "$files" --arg oidc "$oidc" '{
    pr: $pr.number, oidc: $oidc, merged: $pr.merged, base: $pr.base.ref, handle: $pr.user.login, body: ($pr.body // ""),
    mergeSha: $pr.merge_commit_sha, url: $pr.html_url, openedAt: ($pr.created_at // null), files: [$files[] | {filename, status}]
  }' > credit.json
fi
# The site answers {"ok":true} when the credit is recorded. A transient error (GitHub or database busy, merge not seen
# yet) is retried here, then handed to the merger (CREDIT_RETRY_FILE), which retries it every 10 minutes; a refusal
# for a reason that will not change (unknown problem, bad reduction) is final.
# One try of at most 15 s: a slow or failing site must never hold a verdict slot of the merger; the merger retries
# failures later in the background.
for TRY in 1; do
  OUT=$(curl -sS -m 15 -X POST "$SITE/api/verdict" -H "Content-Type: application/json" --data @credit.json 2>&1 || true)
  echo "$OUT"
  printf '%s' "$OUT" | grep -q '"ok":true' && exit 0
  printf '%s' "$OUT" | grep -qE '"error":"(unknown_problem|unknown_step|unknown_target|bad_reduction|too_many_reductions|not_a_single_new_file|not_a_proof|not_formalized_yet|hyps_out_of_range|bad_request)"' && exit 0
done
exit 1
