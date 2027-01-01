#!/usr/bin/env python3
"""Progress by class. usage: progress.py splitdir results.jsonl"""
import json, sys
S = json.load(open(sys.argv[1] + "/split.json")); R = {}
for l in open(sys.argv[2]):
    r = json.loads(l); R[r["cube"], r["case"]] = r
for n in (2, 0, 1):
    J = [(c["cube"], i) for c in S["cubes"] if c["n"] == n for i in range(len(c["subcases"]))]
    D = [R[j] for j in J if j in R]; ok = [r for r in D if r["status"] == "UNSAT" and r["checker"] == "PASS"]
    t = sorted(r["seconds"] for r in ok) or [0]
    print(f"n={n}: {len(ok)}/{len(J)} verified, other {len(D)-len(ok)}, cpu-s mean {sum(t)/len(t):.1f} median {t[len(t)//2]} max {t[-1]}, "
          f"proof {sum(r['proof_bytes'] for r in ok)/1e9:.2f} GB, est. remaining {sum(t)/len(t)*(len(J)-len(ok))/3600:.1f} core-h")
