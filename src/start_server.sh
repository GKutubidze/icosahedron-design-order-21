#!/bin/bash
# Start or resume cubes 0-4 on the shared server: detached, nice 19, idle I/O class.
# Kept as a record. It ran as start.sh in the top folder of the run.
# Cases already verified in step3/results.jsonl are skipped.   usage: start.sh [workers]
cd "$(dirname "$(readlink -f "$0")")" || exit 1
T=/dev/shm/verify_k21_run
tmux -L k21 has-session 2>/dev/null && { echo "already running"; exit 1; }
rm -rf $T; mkdir $T || exit 1
tmux -L k21 new-session -d -s k21 "exec nice -n 19 ionice -c 3 python3 '$PWD/src/run_cases.py' step3/split3 step3/results.jsonl --cubes 0-4 --limit 20000 --heap 400 --workers ${1:-14} --tmp $T >> logs/server_run.log 2>&1"
sleep 1
tmux -L k21 has-session 2>/dev/null && echo "started with ${1:-14} workers" || { echo "FAILED TO START"; tail -n 5 logs/server_run.log; exit 1; }
