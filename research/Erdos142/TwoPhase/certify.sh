#!/bin/sh
set -eu
base=$1
width=$2
threshold=$3
dir=$4
mkdir -p "$dir"
python3 capacity_cnf.py "$base" "$width" "$threshold" "$dir/input.cnf"
answer=0
cadical -q --lrat --no-binary "$dir/input.cnf" "$dir/upper.lrat" > "$dir/solver.txt" || answer=$?
test "$answer" = 20
c++ -O3 -std=c++20 verify_lrat.cpp -o "$dir/verify_lrat"
"$dir/verify_lrat" "$dir/input.cnf" "$dir/upper.lrat" > "$dir/verified.txt"
sha256sum "$dir/input.cnf" "$dir/upper.lrat"
cat "$dir/verified.txt"
