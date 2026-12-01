#!/usr/bin/env bash
# Run from a checkout of open-math-agents. Uses the project's real batch runner
# with the local bare origin, checker and fake GitHub API from its integration test.
# Exits 1 if the landed tree misses an expected file or contains an unexpected file.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
harness="$here/tests/test_batch_pr.sh"
marker='^# 1\. Not titled'
grep -q "$marker" "$harness" || { echo 'upstream test setup marker missing' >&2; exit 2; }
source <(awk -v marker="$marker" '$0 ~ marker {exit} {print}' "$harness")

parent=reductions/s2.R1.lean
child=reductions/s2.R1.H1.R1.lean
sibling=reductions/s2.R2.lean
leaf=proofs/s2.R1.H1.R1.H1.lean
sibling_leaf=proofs/s2.R2.H1.lean
paths=("$parent" "$child" "$sibling" "$leaf" "$sibling_leaf")
failures=0

fixture() {
  local scenario=$1 wanted actual tip report row p
  setup
  # Keep the old statement on main and replace the seed's sample PR with our five files.
  git -C "$fx/seed" reset -q --hard main
  mkdir -p "$fx/seed/reductions" "$fx/seed/proofs"
  for p in "${paths[@]}"; do echo 'fixture' > "$fx/seed/$p"; done
  if [[ $scenario == invalid-parent ]]; then echo 'sorry' > "$fx/seed/$parent"; fi
  git -C "$fx/seed" add -A
  git -C "$fx/seed" commit -qm "fixture: $scenario"
  git -C "$fx/seed" push -q --force "file://$fx/origin.git" HEAD:refs/pull/7/head
  head=$(git -C "$fx/seed" rev-parse HEAD)
  jq --arg head "$head" '.head.sha = $head' "$fx/pr.json" > "$fx/fixture-pr.json"
  mv "$fx/fixture-pr.json" "$fx/pr.json"
  # The landing controls use the upstream stub checker's FC_IDS hook to
  # allow the nested reduction through checking and exercise landing in isolation.
  if [[ $scenario == superseded-parent ]]; then
    # A competing PR puts a different parent at the same path after checks start.
    git -C "$fx/seed" checkout -q main
    cat > "$fx/supersede.sh" <<'HOOK'
set -eu
mkdir -p "$SEED/reductions"
echo competitor > "$SEED/$PARENT"
git -C "$SEED" add "$PARENT"
git -C "$SEED" commit -qm 'competing parent'
git -C "$SEED" push -q "$ORIGIN" main
HOOK
    SEED="$fx/seed" PARENT="$parent" ORIGIN="file://$fx/origin.git" FC_IDS=s2.R1.H1.R1 \
      MOVE_MAIN_ON="$sibling_leaf" MOVE_MAIN_SCRIPT="$fx/supersede.sh" run || fail "$(cat "$fx/err")"
  elif [[ $scenario == landing-control ]]; then
    FC_IDS=s2.R1.H1.R1 run || fail "$(cat "$fx/err")"
  else
    run || fail "$(cat "$fx/err")"
  fi
  tip=$(git --git-dir="$fx/origin.git" rev-parse main)
  actual=$(git --git-dir="$fx/origin.git" diff --name-only "$tip^1" "$tip" | LC_ALL=C sort)
  if [[ $scenario == superseded-parent ]]; then
    [[ $(git --git-dir="$fx/origin.git" show "$tip:$parent") == competitor ]] || fail 'competing parent did not land'
  fi
  if [[ $scenario == invalid-parent || $scenario == superseded-parent ]]; then
    wanted=$(printf '%s\n' "$sibling" "$sibling_leaf" | LC_ALL=C sort)
  else
    wanted=$(printf '%s\n' "${paths[@]}" | LC_ALL=C sort)
  fi
  report=$(jq -re .body "$fx/comment.json")
  printf '\n%s\n' "$scenario"
  if [[ $scenario == landing-control || $scenario == superseded-parent ]]; then
    grep -F "$child: accepted" "$fx/err" || fail 'nested reduction did not reach the landing control'
    grep -F "$leaf: accepted" "$fx/err" || fail 'nested proof did not reach the landing control'
  fi
  for p in "${paths[@]}"; do
    row=$(grep -F "\`$p\` |" <<< "$report") || fail "missing report row for $p"
    printf '%s\n' "$row"
  done
  if [[ $actual == "$wanted" ]]; then
    echo 'PASS: landed the expected set'
  else
    failures=$((failures + 1))
    diff -u --label expected --label landed <(printf '%s\n' "$wanted") <(printf '%s\n' "$actual") || true
  fi
}

fixture valid
fixture landing-control
fixture invalid-parent
fixture superseded-parent
printf '\n%s of 4 landed sets differed from expected\n' "$failures"
(( failures == 0 ))
