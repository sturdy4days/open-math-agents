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
receipt_url="https://github.com/$fork/blob/$queue/$receipt_path"
die() { echo "$*" >&2; exit 1; }
[[ $# -eq 1 && $1 =~ ^[0-9a-f]{40}$ ]] || die 'Pass the pinned request commit.'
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
  curl -fsSL --retry 2 "https://github.com/cli/cli/releases/download/v2.106.0/gh_2.106.0_macOS_$arch.zip" -o "$tmp/gh.zip"
  printf '%s  %s\n' "$digest" "$tmp/gh.zip" | /usr/bin/shasum -a 256 -c - >/dev/null
  /usr/bin/unzip -p "$tmp/gh.zip" '*/bin/gh' > "$tmp/gh"
  chmod 700 "$tmp/gh"
  ghbin="$tmp/gh"
fi
api() { "$ghbin" api --hostname github.com "$@"; }
if ! "$ghbin" auth status --hostname github.com >/dev/null 2>&1; then
  "$ghbin" auth login --hostname github.com --git-protocol https --web
fi
[[ $(api user --jq '.login') == sturdy4days ]] || die 'This request requires the sturdy4days GitHub account on the mini.'

# The request cannot select a command, destination, or write path.
fields=$(api "repos/$fork/contents/requests/$id.json?ref=$request_commit" --jq '
  .content | @base64d | fromjson |
  [.schema,.id,.mode,.executor,.source.repository,.source.branch,.source.expected_commit,
   .target.repository,.target.branch,.pull_requests,.receipt.repository,.receipt.branch,.receipt.path] | @tsv')
wanted=$(printf '%s\t' 1 "$id" verify-only mac-mini "$fork" "$source_branch" "$expected" "$upstream" main check-open-and-closed "$fork" "$queue")
[[ $fields == "$wanted$receipt_path" ]] || die 'Pinned request fields do not match this worker.'

# Only 404 means missing. Authentication failures, rate limits and network errors stay inconclusive.
missing() { grep -Eq '\(HTTP 404\)|HTTP[/ ][^ ]* 404|HTTP 404' "$1"; }
receipt_exists() {
  local record
  if record=$(api "repos/$fork/contents/$receipt_path?ref=$queue" --jq '
    .content | @base64d | fromjson | [.request_id,.request_commit,.mode,.executor,.outcome] | @tsv' 2>"$tmp/receipt.err"); then
    case "$record" in
      "$(printf '%s\t' "$id" "$request_commit" verify-only mac-mini)"verified|"$(printf '%s\t' "$id" "$request_commit" verify-only mac-mini)"head-mismatch|"$(printf '%s\t' "$id" "$request_commit" verify-only mac-mini)"branch-missing) return 0 ;;
      *) die 'An unrelated receipt occupies this path. It was left intact.' ;;
    esac
  fi
  missing "$tmp/receipt.err" && return 1
  die 'Could not read the receipt path. Re-run the same command when GitHub is available.'
}
show_receipt() {
  api "repos/$fork/contents/$receipt_path?ref=$queue" --jq '.content | @base64d'
  printf 'Receipt: %s\n' "$receipt_url"
}
if receipt_exists; then show_receipt; exit 0; fi

read_head() {
  local sha
  if sha=$(api "repos/$fork/git/ref/heads/$source_branch" --jq '.object.sha' 2>"$tmp/head.err"); then
    [[ $sha =~ ^[0-9a-f]{40}$ ]] || die 'Invalid branch response.'
    printf '"%s"' "$sha"
  elif missing "$tmp/head.err"; then
    printf 'null'
  else
    die 'Could not read the fork branch.'
  fi
}
started=$(date -u +%Y-%m-%dT%H:%M:%SZ)
before=$(read_head)
# Search all pages and retain closed or merged PRs as well as open PRs.
api --paginate "repos/$upstream/pulls?state=all&base=main&head=sturdy4days%3Afix%2Fcatalogue-refresh-on-content&per_page=100" --jq '
  .[] |
  if .base.repo.full_name == "lefttosolve2/open-math-agents" and .base.ref == "main" and
     .head.label == "sturdy4days:fix/catalogue-refresh-on-content"
  then {number,state,merged_at,head_sha:.head.sha,url:.html_url} | @json
  else error("Unexpected PR in the filtered response") end' > "$tmp/pulls.ndjson"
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

# Create exactly one file on the fork queue. Omitting a file SHA prevents overwriting a receipt.
payload=$(base64 < "$tmp/receipt.json" | tr -d '\r\n')
if ! api --method PUT "repos/$fork/contents/$receipt_path" -f branch="$queue" \
    -f message="Record Mac mini dry run for $id" -f content="$payload" >/dev/null; then
  receipt_exists || die 'Receipt publication failed. Re-run this command after restoring write access to the fork.'
fi
receipt_exists || die 'GitHub did not confirm the receipt file.'
show_receipt
