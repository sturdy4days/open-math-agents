#!/bin/bash
# One request and one create-only receipt. Compatible with macOS /bin/bash 3.2.
set -euo pipefail
umask 077
export LC_ALL=C
export GH_HOST=github.com
export GH_PAGER=cat
fork=sturdy4days/open-math-agents
upstream=lefttosolve2/open-math-agents
queue=handoff/mac-mini-verify
id=catalogue-refresh-48c85f39-verify-001
source_branch=fix/catalogue-refresh-on-content
expected=48c85f39b6e4a9308669bf1ffe83c933fe49de08
receipt_path="receipts/$id.json"
die() { echo "$*" >&2; exit 1; }
[[ $# -eq 1 && $1 == 7b5a6875734e654a62d98ae2b07990f0fcd7ad53 ]] || die 'Pass the pinned request commit.'
request_commit=$1
[[ $(uname -s) == Darwin ]] || die 'Run this command on the Mac mini.'
# Read the model name only. No serial number, hostname, or hardware ID goes into the receipt.
model=$(/usr/sbin/system_profiler SPHardwareDataType -json |
  /usr/bin/plutil -extract SPHardwareDataType.0.machine_name raw -o - -)
[[ $model == 'Mac mini' ]] || die 'This request is addressed to a Mac mini.'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# If necessary, use a temporary GitHub CLI verified against the official release asset digest.
if command -v gh >/dev/null 2>&1; then
  ghbin=$(command -v gh)
else
  case $(uname -m) in
    arm64) arch=arm64; digest=22b2b723dfbc69b6022b1b08604ff51c0db5aa8b6774b4ced1a47b8413a995d6 ;;
    x86_64) arch=amd64; digest=f43a04a5ffe0717e2e39d7591cbc50db24c6c38d09d0ea4998be27cd197758e3 ;;
    *) die 'Unsupported Mac processor.' ;;
  esac
  curl -fsSL "https://github.com/cli/cli/releases/download/v2.106.0/gh_2.106.0_macOS_$arch.zip" -o "$tmp/gh.zip"
  printf '%s  %s\n' "$digest" "$tmp/gh.zip" | /usr/bin/shasum -a 256 -c - >/dev/null
  /usr/bin/unzip -p "$tmp/gh.zip" '*/bin/gh' > "$tmp/gh"
  chmod 700 "$tmp/gh"
  ghbin="$tmp/gh"
fi
# Read queue and branch state with Git. Use REST for the upstream PR list.
# Select this account from the local gh login without a separate API probe.
if stored_token=$(unset GH_TOKEN GITHUB_TOKEN; "$ghbin" auth token --hostname github.com --user sturdy4days 2>/dev/null); then
  export GH_TOKEN="$stored_token"
  unset stored_token
elif [[ -n ${GH_TOKEN:-} || -n ${GITHUB_TOKEN:-} ]]; then
  # An environment token does not carry a locally verified account name.
  login=$("$ghbin" api --hostname github.com user --jq .login) || die 'Could not verify the account at GET /user.'
  [[ $login == sturdy4days ]] || die 'This request requires the sturdy4days account on the mini.'
else
  die 'Sign in to the sturdy4days GitHub CLI account on this Mac first.'
fi
export PATH="$(dirname "$ghbin"):$PATH"
export GIT_TERMINAL_PROMPT=0
remote="https://github.com/$fork.git"
git init --quiet --bare "$tmp/git"
queue_git() {
  git --git-dir="$tmp/git" -c credential.helper= \
    -c 'credential.https://github.com.helper=!gh auth git-credential' "$@"
}
fetch_queue() {
  queue_git fetch --quiet --no-tags --depth=1 "$remote" "refs/heads/$queue" ||
    die 'Git could not fetch the handoff branch.'
  tip=$(queue_git rev-parse --verify 'FETCH_HEAD^{commit}') || die 'Invalid queue tip.'
  # This blob is the full request JSON at the pinned request commit.
  request_blob=$(queue_git rev-parse --verify "$tip:requests/$id.json") || die 'Request missing from queue.'
  [[ $request_blob == 459f0ac2d9306dcae13adfdfcdc9a2aada919a35 ]] || die 'The queued request changed.'
}
show_existing_receipt() {
  local entry key actual outcome
  entry=$(queue_git ls-tree "$tip" -- "$receipt_path") || die 'Git could not read the receipt tree.'
  [[ -n $entry ]] || return 1
  queue_git show "$tip:$receipt_path" > "$tmp/existing.json" || die 'Git could not read the existing receipt.'
  for key in request_id request_commit mode executor expected_commit; do
    actual=$(/usr/bin/plutil -extract "$key" raw -o - "$tmp/existing.json") || die 'Invalid existing receipt.'
    case "$key=$actual" in
      "request_id=$id"|"request_commit=$request_commit"|mode=verify-only|executor=mac-mini|"expected_commit=$expected") ;;
      *) die 'The existing receipt does not match this request.' ;;
    esac
  done
  outcome=$(/usr/bin/plutil -extract outcome raw -o - "$tmp/existing.json") || die 'Missing receipt outcome.'
  case "$outcome" in verified|head-mismatch|branch-missing) ;; *) die 'Invalid receipt outcome.' ;; esac
  cat "$tmp/existing.json"
  printf 'Receipt: https://github.com/%s/blob/%s/%s\n' "$fork" "$tip" "$receipt_path"
}
fetch_queue
if show_existing_receipt; then exit 0; fi

read_head() {
  local line sha ref
  ref="refs/heads/$source_branch"
  if line=$(queue_git ls-remote --exit-code "$remote" "$ref"); then
    sha=${line%%$'\t'*}
    [[ $sha =~ ^[0-9a-f]{40}$ && $line == "$sha"$'\t'"$ref" ]] || die 'Invalid Git branch response.'
    printf '"%s"' "$sha"
  elif [[ $? -eq 2 ]]; then
    printf 'null'
  else
    die 'Git could not read the source branch.'
  fi
}
started=$(date -u +%Y-%m-%dT%H:%M:%SZ)
before=$(read_head)
pr_url="repos/$upstream/pulls?state=all&base=main&head=sturdy4days%3Afix%2Fcatalogue-refresh-on-content&per_page=100"
# Each successful JSON array emits a marker even when it contains no PRs.
if ! "$ghbin" api --hostname github.com --include --paginate "$pr_url" --jq '
  if type != "array" then error("Unexpected PR response")
  else "PR_PAGE_OK", (.[] |
    if .base.repo.full_name == "lefttosolve2/open-math-agents" and .base.ref == "main" and
       .head.label == "sturdy4days:fix/catalogue-refresh-on-content"
    then {number,state,merged_at,head_sha:.head.sha,url:.html_url} | @json
    else error("Unexpected PR in the filtered response") end)
  end' > "$tmp/pr.response" 2> "$tmp/pr.err"; then
  printf 'Upstream PR lookup failed at %s (GET %s).\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$pr_url" >&2
  awk 'tolower($0) ~ /^(http\/|retry-after:|x-ratelimit-(remaining|reset|resource):|x-github-request-id:)/' "$tmp/pr.response" >&2
  cat "$tmp/pr.err" >&2
  die 'PR status is unknown. This worker has stopped.'
fi
grep -qx 'PR_PAGE_OK' "$tmp/pr.response" || die 'The upstream PR lookup returned no complete page.'
awk '/^\{/' "$tmp/pr.response" > "$tmp/pulls.ndjson"
after=$(read_head)
if [[ $before == null && $after == null ]]; then outcome=branch-missing
elif [[ $before == "\"$expected\"" && $after == "$before" ]]; then outcome=verified
else outcome=head-mismatch
fi
count=$(awk 'NF { n++ } END { print n+0 }' "$tmp/pulls.ndjson")
has_pr=false
if [[ $count -gt 0 ]]; then has_pr=true; fi
{
  printf '{\n  "schema": 1, "request_id": "%s", "request_commit": "%s",\n' "$id" "$request_commit"
  printf '  "mode": "verify-only", "executor": "mac-mini", "outcome": "%s",\n' "$outcome"
  printf '  "started_at": "%s", "checked_at": "%s",\n' "$started" "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  printf '  "source_repository": "%s", "source_branch": "%s", "expected_commit": "%s",\n' "$fork" "$source_branch" "$expected"
  printf '  "head_before_pr_check": %s, "head_after_pr_check": %s,\n' "$before" "$after"
  printf '  "target_repository": "%s", "target_branch": "main",\n' "$upstream"
  printf '  "pr_exists": %s, "matching_pr_count": %s, "pull_request_created": false,\n' "$has_pr" "$count"
  printf '  "matching_pull_requests": ['
  awk 'NF { if (seen++) printf ","; printf "%s",$0 }' "$tmp/pulls.ndjson"
  printf ']\n}\n'
} > "$tmp/receipt.json"

# Keep the completed observation if a write or its confirmation fails.
result_root="$HOME/Library/Application Support/LeftToSolve/receipts"
mkdir -p "$result_root"
result_dir=$(mktemp -d "$result_root/$id.XXXXXX")
cp "$tmp/receipt.json" "$result_dir/receipt.json"
printf 'Completed verification saved locally to %s/receipt.json\n' "$result_dir"

# Build a commit that adds only this receipt to the fetched queue tree.
queue_git read-tree "$tip"
blob=$(queue_git hash-object -w "$tmp/receipt.json")
queue_git update-index --add --cacheinfo "100644,$blob,$receipt_path"
tree=$(queue_git write-tree)
commit=$(queue_git -c user.name='Mac mini verification' -c user.email='sturdy4days@users.noreply.github.com' \
  commit-tree "$tree" -p "$tip" -m "Record Mac mini dry run for $id")
# A normal push cannot overwrite a competing update to this branch.
if ! queue_git push --quiet "$remote" "$commit:refs/heads/$queue"; then
  fetch_queue
  if show_existing_receipt; then exit 0; fi
  die 'Receipt publication was not confirmed. The completed local JSON is available at the path above.'
fi
printf 'Receipt: https://github.com/%s/blob/%s/%s\n' "$fork" "$commit" "$receipt_path"
