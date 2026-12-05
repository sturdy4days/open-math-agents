#!/usr/bin/env bash
set -euo pipefail
[[ $1 == commit ]]
w=$2
candidate=$4
root="$w/checktree"
fc="$w/formal-conjectures"
mkdir -p "$root" "$TRACE"
file=$(git -C "$WS" diff --name-only "$candidate^" "$candidate")
case "$file" in reductions/s2.R*.lean|proofs/s2.R*.lean) ;; *) echo "Unexpected fixture $file" >&2; exit 2;; esac
srcblob=$(git -C "$WS" rev-parse "$candidate:$file")
expected=$(git hash-object "$FIXTURE_SOURCES/$file")
[[ $srcblob == "$expected" ]]
name="${file//\//_}"
start=$(date +%s%N)
git -C "$WS" archive "$candidate" data tools statements reductions proofs | tar xf - -C "$root"
git init -q "$fc"
printf '%s\n' "$(git -C "$OMA_FC" rev-parse --absolute-git-dir)/objects" > "$fc/.git/objects/info/alternates"
git -C "$fc" update-ref HEAD "$(git -C "$OMA_FC" rev-parse HEAD)"
cp "$OMA_FC/lean-toolchain" "$OMA_FC/lakefile.toml" "$OMA_FC/lake-manifest.json" "$fc/"
for dir in FormalConjectures FormalConjecturesForMathlib FormalConjecturesUtil; do ln -s "$OMA_FC/$dir" "$fc/$dir"; done
mkdir -p "$fc/.lake"
ln -s "$OMA_FC/.lake/packages" "$fc/.lake/packages"
git -C "$WS" ls-tree -r --name-only "$candidate^" -- statements reductions > "$TRACE/$name.parents"
set +e
(cd "$root" && OMA_FC="$fc" LEAN_NUM_THREADS=1 bash tools/check.sh "$file" "$TRACE/$name.verdict") > "$TRACE/$name.log" 2>&1
rc=$?
set -e
end=$(date +%s%N)
jq -n --arg file "$file" --arg sha "$candidate" --arg blob "$srcblob" --argjson start "$start" --argjson end "$end" --argjson rc "$rc" '{file:$file,candidate:$sha,blob:$blob,start_ns:$start,end_ns:$end,exit:$rc}' > "$TRACE/$name.timing"
if [[ -s "$TRACE/$name.verdict" ]]; then cat "$TRACE/$name.verdict"; else echo '{"verdict":"fault","reason":"real checker did not produce a verdict"}'; fi
