#!/usr/bin/env python3
"""Solve subcases with CaDiCaL and check every LRAT proof with cake_lsr.

For each subcase: CNF = base_XX.cnf + the subcase's unit clauses. CaDiCaL writes a
binary LRAT proof into a pipe; the verified checker cake_lsr reads the same CNF file
and the proof from that pipe, while its size and SHA-256 are recorded. A subcase
counts as done only if CaDiCaL exits with 20 AND the checker prints exactly
"s VERIFIED UNSAT" (its exit status is 0 even on failure, so it is not used).
If CaDiCaL reports SAT, the model is saved and the whole run stops.

usage: run_cases.py splitdir results.jsonl [--workers N] [--limit SEC] [--sample N] [--cubes A-B]
       [--keep DIR]   also store the proofs of this run, zstd-compressed
"""
import argparse, concurrent.futures as cf, hashlib, json, os, random, signal, subprocess, sys, tempfile, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
CADICAL = HERE + "/../tools/cadical/build/cadical"
CHECKER = HERE + "/../tools/cake_lpr/cake_lsr"
stop, lock = threading.Event(), threading.Lock()

def available_mb():
    return next(int(l.split()[1]) // 1024 for l in open("/proc/meminfo") if l.startswith("MemAvailable"))

def run(job, a):
    """Retry with a larger checker heap if (only) the checker ran out of memory."""
    for heap in (a.heap, 2 * a.heap, 4 * a.heap):
        while available_mb() < a.min_free and not stop.is_set():
            time.sleep(5)
        r = attempt(job, a, heap)
        if r is None or "heap space exhausted" not in r["checker"]:
            return r
    return r

def attempt(job, a, heap):
    cube, i, units = job
    if stop.is_set():
        return None
    with tempfile.TemporaryDirectory(dir=a.tmp) as d:
        cnf, fifo = d + "/f.cnf", d + "/p"
        head, body = open(f"{a.split}/base_{cube:02d}.cnf").read().split("\n", 1)
        _, _, nv, nc = head.split()
        text = f"p cnf {nv} {int(nc) + len(units)}\n" + body + "".join(f"{u} 0\n" for u in units)
        open(cnf, "w").write(text)
        os.mkfifo(fifo)
        t0 = time.time()
        sol = subprocess.Popen(["nice", "-n", "19", CADICAL, "-q", "--unsat", "--lrat", "-t", str(a.limit), cnf, fifo],
                               stdout=open(d + "/out", "w"), stderr=subprocess.STDOUT)
        chk = subprocess.Popen(["nice", "-n", "19", CHECKER, f"--CML_HEAP_SIZE={heap}", "--CML_STACK_SIZE=100", cnf],
                               stdin=subprocess.PIPE, stdout=open(d + "/chk", "w"), stderr=subprocess.STDOUT)
        sha, size = hashlib.sha256(), 0
        keep = None
        if a.keep:
            keep = subprocess.Popen(["zstd", "-q", "-3", "-o", f"{a.keep}/c{cube:02d}_{i:04d}.lrat.zst"], stdin=subprocess.PIPE)
        with open(fifo, "rb") as p:
            while chunk := p.read(1 << 18):
                sha.update(chunk); size += len(chunk)
                try: chk.stdin.write(chunk)
                except BrokenPipeError: pass          # the verdict line decides
                if keep: keep.stdin.write(chunk)
        code = sol.wait(); ts = time.time() - t0
        try: chk.stdin.close()
        except BrokenPipeError: pass
        if keep: keep.stdin.close(); keep.wait()
        chk.wait()
        verdict = open(d + "/chk").read().strip()
        if code == 10:
            stop.set()
            open(f"SAT_WITNESS_cube{cube}_{i}.log", "w").write(open(d + "/out").read())
            open(f"SAT_WITNESS_cube{cube}_{i}.cnf", "w").write(text)
        status = {10: "SAT", 20: "UNSAT"}.get(code, "UNKNOWN")
        return dict(cube=cube, case=i, units=units, status=status,
                    checker="PASS" if code == 20 and verdict == "s VERIFIED UNSAT" else "NONE" if code != 20 else "FAIL: " + verdict[:200],
                    seconds=round(ts, 2), check_lag=round(time.time() - t0 - ts, 2), proof_bytes=size, heap=heap,
                    proof_sha256=sha.hexdigest(), cnf_sha256=hashlib.sha256(text.encode()).hexdigest())

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("split"); ap.add_argument("out")
    ap.add_argument("--workers", type=int, default=16); ap.add_argument("--limit", type=int, default=3600)
    ap.add_argument("--sample", type=int); ap.add_argument("--heap", type=int, default=280)
    ap.add_argument("--min-free", type=int, default=3500, help="pause new jobs below this many MB available")
    ap.add_argument("--cubes", help="only these cubes, e.g. 5-22")
    ap.add_argument("--keep"); ap.add_argument("--tmp", default="/dev/shm")
    a = ap.parse_args()
    S = json.load(open(a.split + "/split.json"))
    jobs = [(c["cube"], i, s["units"]) for c in S["cubes"] for i, s in enumerate(c["subcases"])]
    if a.cubes:
        lo, hi = map(int, a.cubes.split("-")); jobs = [j for j in jobs if lo <= j[0] <= hi]
    done = set()
    if os.path.exists(a.out):
        for l in open(a.out):
            r = json.loads(l)
            if r["status"] == "UNSAT" and r["checker"] == "PASS": done.add((r["cube"], r["case"]))
    jobs = [j for j in jobs if (j[0], j[1]) not in done]
    random.Random(1).shuffle(jobs)          # random order gives unbiased progress estimates
    if a.sample: jobs = jobs[:a.sample]
    signal.signal(signal.SIGTERM, lambda *_: stop.set())
    with open(a.out, "a") as out, cf.ThreadPoolExecutor(a.workers) as ex:
        for f in cf.as_completed([ex.submit(run, j, a) for j in jobs]):
            r = f.result()
            if r is None: continue
            out.write(json.dumps(r) + "\n"); out.flush()
            if r["status"] == "SAT": print("SAT FOUND", r["cube"], r["case"], flush=True)
            if r["checker"].startswith("FAIL"): print("CHECKER FAILURE", r, flush=True)
    print("stopped early (SAT or signal)" if stop.is_set() else "finished", flush=True)
    sys.exit(1 if stop.is_set() else 0)

main()
