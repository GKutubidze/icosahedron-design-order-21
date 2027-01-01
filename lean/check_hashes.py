#!/usr/bin/env python3
"""Compare the formulas written by the Lean program with the ones that were checked in Step 3.
Only reads step3/. usage: check_hashes.py [workers]

1. `dimacs base c` equals step3/split3/base_cc.cnf byte for byte, for the 23 cubes.
2. For each of the 8,590 subcases the Lean program writes the complete file text of `formula c q`;
   its SHA-256 equals cnf_sha256 in step3/results.jsonl and in step3/cases.csv. That hash was
   taken over the complete file given to cake_lsr (src/run_cases.py, lines 41-48 and 73).
"""
import csv, hashlib, json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
STEP3 = os.path.join(HERE, "..", "step3")
EXE = os.path.join(HERE, ".lake/build/bin/dimacs")

def check_base(c):
    p = subprocess.Popen(["nice", "-n", "19", EXE, "base", str(c)], stdout=subprocess.PIPE)
    with open(f"{STEP3}/split3/base_{c:02d}.cnf", "rb") as f:
        size = 0
        while True:
            x, y = p.stdout.read(1 << 20), f.read(1 << 20)
            assert x == y, f"base file {c} differs"
            if not x:
                break
            size += len(x)
    assert p.wait() == 0
    return size

def check_cases(job):
    c, lo, hi = job
    p = subprocess.Popen(["nice", "-n", "19", EXE, "cube", str(c), str(lo), str(hi)], stdout=subprocess.PIPE)
    found = []
    while line := p.stdout.readline():
        word, i, n = line.split()
        assert word == b"case"
        sha, left = hashlib.sha256(), int(n)
        while left:
            part = p.stdout.read(min(left, 1 << 20))
            assert part
            sha.update(part)
            left -= len(part)
        found.append(((c, int(i)), sha.hexdigest(), int(n)))
    assert p.wait() == 0
    return found

def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    rows = [json.loads(l) for l in open(f"{STEP3}/results.jsonl")]
    recorded = {(r["cube"], r["case"]): r["cnf_sha256"] for r in rows}
    table = {(int(r["cube"]), int(r["case"])): r for r in csv.DictReader(open(f"{STEP3}/cases.csv"))}
    assert len(rows) == len(recorded) == len(table) == 8590
    assert all(r["status"] == "UNSAT" and r["cake_lsr"] == "PASS" for r in table.values())
    number = {c: 1 + max(i for d, i in recorded if d == c) for c in range(23)}
    with ThreadPoolExecutor(workers) as ex:
        sizes = list(ex.map(check_base, range(23)))
        print(f"base files: {len(sizes)}/23 identical, {sum(sizes):,} bytes", flush=True)
        # ask for 1000 more than recorded, so that an extra subcase on the Lean side would show up
        jobs = [(c, lo, lo + 20 if lo + 20 < n else n + 1000) for c, n in number.items() for lo in range(0, n, 20)]
        seen, good, size = set(), 0, 0
        for found in ex.map(check_cases, jobs):
            for key, sha, n in found:
                assert key in recorded and key not in seen, f"unexpected subcase {key}"
                seen.add(key)
                size += n
                if sha == recorded[key] == table[key]["cnf_sha256"]:
                    good += 1
                else:
                    print("MISMATCH", key, sha, recorded[key], flush=True)
    print(f"subcases: {good}/{len(recorded)} hashes equal, {len(seen)} written by Lean, {size:,} bytes hashed")
    ok = good == len(seen) == len(recorded) == 8590
    print("PASS" if ok else "FAIL")
    sys.exit(not ok)

if __name__ == "__main__":
    main()
