# Move of cubes 0-4 from the laptop to a shared server, 2027-01-01

- Laptop run stopped 17:22:48 (driver killed first, then its 24 children; none left). Results: 7,696 complete lines, all UNSAT + PASS, all distinct, no truncated line. Raw backup: `step3/results.laptop-20270101-172250.jsonl`, sha256 starts 858fa53ebaef5c85ed72.
- Server run started 17:22:59 in a folder of its own with 894 cases left: `start.sh 14` (= `src/start_server.sh`). Solver and checker flags unchanged; only `--tmp /dev/shm/verify_k21_run` was added, so that stopping can clean up exactly its own files.
- Server: Ubuntu 26.04.1, Threadripper PRO 7965WX (24 cores / 48 threads), 122 GB RAM, 2 GPUs (not used). Binaries copied, not rebuilt; 28 files checked by SHA-256 (`logs/server_manifest.sha256`).
- Replay of cube 16 case 23: same CNF hash, proof size and proof hash as the laptop. 17.16 s laptop under load, 7.25 s server idle, 9.70 s server with 14 workers running.
- Server run finished between 22:51 and 23:06 (log: "finished"): 894 new rows, all UNSAT + PASS, no SAT witness. All 28 files still matched the manifest afterwards. The copied-back results.jsonl has the server's hash (sha256 starts 8ada225c131cfe7de5ba), and the laptop's 7,696 rows are its exact beginning.
- Five of the 894 server cases, drawn at random, one per cube 0-4, were rechecked on the laptop: same proof hash, lrat-check, and Kissat + drat-trim all pass (`logs/recheck_n2.log`).
