#!/usr/bin/env bash
set -euo pipefail
source /workspace/.oma-config/activate
root=$(cd "$(dirname "$0")" && pwd)
fx="$root/fixture"
export WS="$fx/ws" BC="$fx/bc" PATH="$fx/bin:$PATH" REPO=o/r
export OMA_SITE=http://127.0.0.1:9
export BATCH_ORDER_FILE="$fx/order.json" BATCH_RECEIPTS_FILE="$fx/receipts.json"
touch "$fx/open-paths"
export BATCH_OPEN_PATHS="$fx/open-paths"
export BATCH_NESTED_REDUCTIONS=1 DRY_RUN=1 LANES=1
export CHECK="$root/real-check.sh" TRACE="$root/timings" FIXTURE_SOURCES="${FIXTURE_SOURCES:-/workspace/.oma-config/client/.oma/local-replay-188981}"
export GIT_AUTHOR_NAME="offline fixture" GIT_AUTHOR_EMAIL=fixture@invalid GIT_COMMITTER_NAME="offline fixture" GIT_COMMITTER_EMAIL=fixture@invalid
export GIT_TERMINAL_PROMPT=0
unset GH_TOKEN GITHUB_TOKEN
start=$(date +%s)
bash "$root/trusted/tools/batch_pr.sh" 7 > "$root/report.txt" 2> "$root/run.log"
echo "$(( $(date +%s)-start ))" > "$root/wall-seconds.txt"
