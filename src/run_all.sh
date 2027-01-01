#!/bin/bash
# Full certified run. Resumable: cases already verified in results.jsonl are skipped.
cd "$(dirname "$0")/.."
run() { python3 src/run_cases.py step3/split3 step3/results.jsonl --workers "${W:-12}" --limit 20000 "$@"; }
run --cubes 5-22 --heap 280 && run --cubes 0-4 --heap 400
echo "exit $?"; python3 src/progress.py step3/split3 step3/results.jsonl
