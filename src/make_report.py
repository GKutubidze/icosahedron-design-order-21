#!/usr/bin/env python3
"""Audit the run and write VERIFICATION_REPORT.md and step3/cases.csv.

The verdict is computed, not typed: every subcase listed in split.json must have a
record with UNSAT + checker PASS, the same unit clauses, and a CNF hash equal to the
hash recomputed here from base_XX.cnf; and every cube's coverage must be certified."""
import csv, hashlib, json, os, re
os.chdir(os.path.dirname(os.path.abspath(__file__)) + "/..")
rd = lambda p: open(p).read() if os.path.exists(p) else "(missing)"
orb, S = json.load(open("step1/orbits.json")), json.load(open("step3/split3/split.json"))
R, sat, fails = {}, [], 0
for l in open("step3/results.jsonl"):
    r = json.loads(l)
    sat += [r] if r["status"] == "SAT" else []
    fails += r["checker"].startswith("FAIL")
    if r["status"] == "UNSAT" and r["checker"] == "PASS": R[r["cube"], r["case"]] = r
cover = set(map(int, re.findall(r"^cover (\d+): cake_lpr: s VERIFIED UNSAT \| lrat-check: c VERIFIED", rd("logs/cover3_production.log"), re.M)))
assert [c["cube"] for c in S["cubes"]] == [r["index"] for r in orb["reps"]] == list(range(23))
rows, table, bad = [], [], []
for c, rep in zip(S["cubes"], orb["reps"]):
    k = c["cube"]; head, body = open(f"step3/split3/base_{k:02d}.cnf").read().split("\n", 1)
    _, _, nv, nc = head.split(); ok = []; prefix = {}       # hash state after header + body, by number of unit clauses
    for i, s in enumerate(c["subcases"]):
        r = R.get((k, i))
        if r is None: continue
        m = len(s["units"])
        if m not in prefix: prefix[m] = hashlib.sha256(f"p cnf {nv} {int(nc)+m}\n".encode() + body.encode())
        h = prefix[m].copy()
        h.update("".join(f"{u} 0\n" for u in s["units"]).encode())
        if r["units"] != s["units"] or r["cnf_sha256"] != h.hexdigest(): bad.append((k, i)); continue
        ok.append(r); rows.append([k, i, *s["apex"], s["orbit"], s["stab"], r["status"], r["checker"], r["seconds"], r["proof_bytes"], r["proof_sha256"], r["cnf_sha256"]])
    t = [r["seconds"] for r in ok] or [0]
    done = len(ok) == len(c["subcases"]) and k in cover and sum(s["orbit"] for s in c["subcases"]) == c["assignments"]
    table.append((k, c["n"], rep["orbit"], rep["stab"], c["assignments"], len(c["subcases"]), len(ok), k in cover, sum(t) / 3600, max(t), sum(r["proof_bytes"] for r in ok) / 1e9, done))
with open("step3/cases.csv", "w") as f:
    w = csv.writer(f); w.writerow("cube case apex_78 apex_89 apex_9_10 orbit stab status cake_lsr seconds proof_bytes proof_sha256 cnf_sha256".split()); w.writerows(rows)
total, got = sum(x[5] for x in table), sum(x[6] for x in table)
if sat: verdict = "**A SUBCASE IS SATISFIABLE. See SAT_WITNESS files.**"
elif all(x[-1] for x in table) and not bad: verdict = "**VERIFIED: all 23 cubes are UNSAT, every proof passed the checker. K_21 has no decomposition into 7 icosahedra.**"
else: verdict = f"**INCOMPLETE: {got} of {total} subcases verified so far, {sum(x[-1] for x in table)} of 23 cubes finished. The claim is not yet established.**"
o = orb["reps"]; L = []
LAPTOP = "step3/results.laptop-20270101-172250.jsonl"      # backup taken when the run moved to the server
lap = {(r["cube"], r["case"]) for r in map(json.loads, open(LAPTOP)) if r["status"] == "UNSAT" and r["checker"] == "PASS"}
runs = [json.loads(l) for l in rd("logs/test_pipeline.log").splitlines() if l.startswith("{")]
tot = {}
for r in runs:
    for a, c in r["results"].items(): tot[a] = tot.get(a, 0) + c
pipe = "\n".join([f"{sum(sum(r['packings_by_blocks'].values()) for r in runs)} packings, cubes reached: {len(set().union(*[r['cubes_hit'] for r in runs]))} of 23, mismatches: {sum(r['mismatches'] for r in runs)}"]
                 + [f"{a}: {c}" for a, c in tot.items()])
full = {}                                                   # cube -> largest run; its seeds include those of smaller runs
for l in (rd("logs/test_fullsize.log") + rd("logs/test_fullsize_more.log")).splitlines():
    if l.startswith("{"):
        r = json.loads(l); full[r["cube"]] = max(full.get(r["cube"], r), r, key=lambda q: q["structures"])
fsum = lambda key: sum(r.get(key, 0) for r in full.values())
mut = [l for l in rd("logs/test_fullsize_mutants.log").splitlines() if l.startswith(("caught", "MISSED"))]
fulltxt = "\n".join([f"files tested: {len(full)} of 23, clauses: {fsum('clauses')}, structures: {fsum('structures')}, mean number of badly covered edges: {fsum('bad edges') / max(1, fsum('structures')):.0f} of 210",
                     f"false clauses without excuse: {fsum('UNEXCUSED')}; remaining formula satisfiable: {fsum('solver SAT')} of {fsum('structures')}; clauses that held in no structure: {fsum('false_in_every_structure')}",
                     f"controls (one vertex in 5 blocks, one in 3) rejected: {fsum('control caught')} of {fsum('structures')}",
                     f"planted encoder bugs caught: {sum(l.startswith('caught') for l in mut)} of {len(mut)}"])
pilot = [json.loads(l) for l in open("step3/pilot_without_n4.jsonl")]
pilot = sum(r["cube"] >= 5 and r["status"] == "UNSAT" and r["checker"] == "PASS" for r in pilot)
n2 = [x for x in table if x[1] == 2]
P = L.append
P(f"""# Verification report: K_21 into 7 icosahedra

{verdict}

## 1. Symmetry reduction

|H| = {orb['H']}, admissible B0 blocks = {orb['admissible']}, H-orbits = {len(o)}. Orbit sizes sum to {sum(r['orbit'] for r in o)}; |orbit| x |Stab| = {orb['H']} for all orbits: {all(r['orbit'] * r['stab'] == orb['H'] for r in o)}.
Second method (coordinates for the icosahedron, backtracking for H, Burnside instead of orbits):
```
{rd('logs/step1_B.log').split('real')[0].strip()}
```

## 2. Encoding and sanity checks

Specification (variables, clauses, and why it is exact), from `src/encode.py`:
```
{rd('src/encode.py').split('"""')[1].strip()}
```
K_16, SAT enumeration, both design checkers, and proof that the enumeration is complete (LRAT, cake_lpr):
```
{rd('logs/k16_allsat.log').split('real')[0].strip()}
{rd('logs/k16_check.log').strip()}
{rd('logs/k16_complete.log').strip()}
```
K_16, brute force without SAT:
```
{rd('logs/k16_bruteforce.log').split('real')[0].strip()}
```
The known value 2000 is the count with the three pentagons fixed and the antipode of 0 left free. Fixing the antipode as well gives 200.

K_21 relaxed to 4 and 5 blocks, and planted packings:
```
{rd('logs/relaxed_k4.log').strip()}
{rd('logs/relaxed_k5.log').strip()}
```
K_21 relaxed to 6 blocks: {"a packing was found, see logs" if re.search("^s SATISFIABLE", rd("step2/relaxed_k6.log"), re.M) else "no answer within the 25-minute limit (UNKNOWN). Whether 6 blocks fit is undecided, and this run is no evidence either way"}.

End-to-end test of the production files (`src/test_pipeline.py`). Random packings, found without SAT and without the encoder and then relabelled, are carried through the reduction to their cube and subcase. The CNF used in the run must accept them once the clauses demanding missing blocks or edges are removed. Controls must be rejected:
```
{pipe}
```
Full-size test of the production files (`src/test_fullsize.py`): seven genuine icosahedra on 21 points with every vertex in exactly 4 blocks. Since this is not a decomposition, some edges are covered twice or not at all. Only clauses about those edges, or about flags outside the class of the cube, may be false:
```
{fulltxt}
```
Ordering constraint N3 on its own (`src/test_n3.py`):
```
{rd('logs/test_n3.log').split('real')[0].strip()}
```
Constraint N4, two-sided unit test:
```
{rd('logs/test_n4.log').strip()}
```

## 3. Certified UNSAT runs

Direct solving, 15 minutes per cube with LRAT logging, earlier encoding without C7 (timed out, so the cubes were split):
```
{rd('logs/bench_summary.log').strip()}
```
Each cube is split by the apexes q of the P1 pentagon edges 78, 89, 9-10 in B1, one case per orbit of Stab_H(B0). Coverage is certified on the formula without N4.
Machines: {len(lap & set(R))} subcases ran on a laptop (i7-14650HX) and {len(set(R) - lap)} on a shared server (Threadripper PRO 7965WX, Ubuntu 26.04), with the same scripts, CNF files, CaDiCaL and cake_lsr binaries (equal SHA-256, `logs/migration_to_server.md`). Solver times below mix the two machines.
Each proof was streamed from CaDiCaL into cake_lsr. Failed checks: {fails}. CNF/unit mismatches found by this audit: {len(bad)}.

| cube | n | orbit | Stab | assignments | subcases | verified | coverage proof | solver core-h | slowest s | proof GB | done |
|---|---|---|---|---|---|---|---|---|---|---|---|""")
for x in table:
    P(f"| {x[0]} | {x[1]} | {x[2]} | {x[3]} | {x[4]} | {x[5]} | {x[6]} | {'PASS' if x[7] else 'no'} | {x[8]:.2f} | {x[9]:.0f} | {x[10]:.1f} | {'yes' if x[11] else 'no'} |")
P(f"""| all | | {sum(x[2] for x in table)} | | {sum(x[4] for x in table)} | {total} | {got} | {len(cover)}/23 | {sum(x[8] for x in table):.1f} | {max(x[9] for x in table):.0f} | {sum(x[10] for x in table):.0f} | |

Every subcase (time, proof size, checker result, proof and CNF hashes) is in `step3/cases.csv`.
Cross-check of sample cases with Kissat + drat-trim, and CaDiCaL + lrat-check:
```
{rd('logs/recheck_sample.log').strip()}
{rd('logs/recheck_n2.log').strip()}
```
The cases of cubes 0-4 in this list were drawn at random from the server's cases and rechecked on the laptop.

## 4. What the result rests on, beyond the checker

1. The normalization (link pentagons, antipode 6, 23 orbits) and the orbit argument for subcases.
2. The class argument: cubes with n = 2 are refuted with no assumption; cubes with n = 0 assume no flag has n = 2; cubes with n = 1 assume every flag has n = 1. This is an addition to the original plan. It is valid because any flag can be moved to (0, B0) and n does not depend on labels. In a pilot, {pilot} subcases with n = 0 or 1 were also refuted without this assumption.
3. The encoder being a faithful translation (supported by the tests above, not formally proved).
4. The proofs themselves are not stored, because of their size. Each can be regenerated and compared with its recorded hash by `src/recheck_case.sh`.

## 5. Readiness for Phase 2 (Lean 4)

{"**Ready for the reduction, not yet for the certificates.** The non-existence result holds independently, so formalizing the reduction is justified. Connecting the certificates needs a decision first, because the proofs are very large." if verdict.startswith("**VERIFIED") else "Not ready: the run is not complete."}

What a Lean proof needs. Only the direction "a decomposition gives a satisfying assignment" matters; that locally-C5 graphs are icosahedra is not needed.

1. Normal form: every vertex lies in 4 blocks, its links are four 5-cycles on the other 20 vertices, and the antipode of 0 in B0 can be moved to 6.
2. Two finite tables, each entry with a group element as witness: {orb['admissible']} blocks B0 to {len(o)} representatives, and {sum(x[4] for x in table)} partial blocks B1 to {total} representatives.
3. The three-stage class argument for n(v,b) (section 4, item 2).
4. A CNF generator with a proof that every decomposition in normal form satisfies its formula. Its output can be compared with the SHA-256 hashes recorded here.
5. The UNSAT facts: {len(cover)} coverage formulas (small proofs, stored in `step3/split3`) and {total} subcases ({sum(x[10] for x in table) / 1000:.2f} TB of proofs, not stored).

Item 5 is the obstacle. The {sum(x[5] for x in n2)} subcases with n = 2 alone account for {sum(x[10] for x in n2):.0f} GB, about {sum(x[10] for x in n2) / max(1, sum(x[6] for x in n2)):.1f} GB each. No Lean checker has been tried on any of these proofs. Two ways forward:

- (a) State the UNSAT facts in Lean as explicit hypotheses, and leave their verification to cake_lsr outside Lean. The trust boundary is then clear, but the theorem is conditional.
- (b) First make the proofs smaller, by a finer split or a stronger reduction for n = 2, so that a Lean LRAT checker can process them. This needs experiments, and success is not certain.

Recommendation: do items 1-4 with (a), and decide on (b) afterwards. Items 1-4 are needed either way.
""")
open("VERIFICATION_REPORT.md", "w").write("\n".join(L))
print(verdict); print("bad:", len(bad), "fails:", fails)
