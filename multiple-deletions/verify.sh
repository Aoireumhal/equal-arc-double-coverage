#!/usr/bin/env bash
# Replay the shipped certificates with the Python standard library.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for instance in 5-2-2 6-2-2 6-2-3 7-2-2 8-2-2 9-2-2; do
    diagram=$(python3 -B 全宽相图/verify.py "全宽相图/$instance.json.gz")
    diff -u "全宽相图/核验$instance.txt" <(printf '%s\n' "$diagram")
    printf '%s\n' "$diagram"
done
python3 -B 全宽相图/verify_nine_layouts.py
python3 -B 短窗结构/replay_eight_intermediate.py
python3 -B 短窗结构/replay_small_line.py
python3 -B 短窗结构/verify_period.py
python3 -B 短窗结构/verify_first_transition.py
python3 -B check_grid.py
python3 -B check_noncoprime.py
python3 -B 高重非互素/check.py
