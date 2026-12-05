#!/usr/bin/env bash
# Rebuild the synthetic six-file selected batch in local scratch and run real Lean.
set -euo pipefail
evidence=$(cd "$(dirname "$0")" && pwd)
source /workspace/.oma-config/activate
scratch=$(mktemp -d /workspace/lts-ci/real-nested-replay.XXXXXX)
mkdir -p "$scratch/trusted"
tar -xzf "$evidence/selected-runner-tools.tar.gz" -C "$scratch/trusted"
cp "$evidence"/{setup.py,run.sh,real-check.sh,verify.py,runner.patch} "$scratch/"
export FIXTURE_SOURCES="/workspace/.oma-config/client/.oma/$(basename "$scratch")"
export RESULTS_DEST="$scratch/verified"
printf 'Disposable replay directory: %s\n' "$scratch"
python3 "$scratch/setup.py"
bash "$scratch/run.sh"
python3 "$scratch/verify.py"
cat "$scratch/report.txt"
