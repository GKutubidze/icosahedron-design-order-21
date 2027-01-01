# Verification report: K_21 into 7 icosahedra

**VERIFIED: all 23 cubes are UNSAT, every proof passed the checker. K_21 has no decomposition into 7 icosahedra.**

## 1. Symmetry reduction

|H| = 4000, admissible B0 blocks = 35320, H-orbits = 23. Orbit sizes sum to 35320; |orbit| x |Stab| = 4000 for all orbits: True.
Second method (coordinates for the icosahedron, backtracking for H, Burnside instead of orbits):
```
coordinates: 12 vertices, 30 edges, rings 5/5
admissible B0 edge sets: 35320
|H| = 4000
Burnside: 92000 fixed pairs / 4000 = 23 orbits (remainder 0), closed on sample: yes
```

## 2. Encoding and sanity checks

Specification (variables, clauses, and why it is exact), from `src/encode.py`:
```
SAT encoding of "K_n decomposes into icosahedra", normalized around vertex 0.

n = 16: 4 blocks, 3 per vertex.   n = 21: 7 blocks, 4 per vertex.

Variables
  x[e,b]  edge e lies in block b
  y[e]    edge e is uncovered (slack; forced false unless --relaxed)
  m[v,b]  vertex v lies in block b
  t[T]    triangle T has all three edges in one common block
  a[uv,b] u and v are antipodal vertices of block b
  S[v,{z,q}]   edges vz and vq lie in a common block                (only with --n)
  h[v,z,q,b]   z is the antipode of v in b, zq is in b, and S[v,{z,q}]  (only with --n)
  s       counter outputs: "at least j of the first i literals are true"

Constraints
  C1  every edge is in exactly one block, or uncovered
  C2  for every v,b: the number of edges vw in block b is 5 if m[v,b], else 0
  C3  t[uvw] <-> uv, uw, vw lie in a common block
  C4  every covered edge is in exactly two triangles with t true
  C5  every block has exactly 12 vertices
  C6  every vertex is in exactly r blocks (at most r when --relaxed)
  C7  antipodes: every vertex of block b has exactly one antipode in b; if u,v are
      antipodal in b, then uv is not in b, no w is joined to both in b, and every
      other vertex w of b is joined to u or to v in b
  N1  normalization: the link of 0 in block i (i < r) is the 5-cycle
      P_i = (5i+1..5i+5), and blocks i >= r miss vertex 0
  N2  (--cube) block 0 is exactly the given edge set
  N3  (--sym) blocks r..k-1 are ordered by their vertex vectors, lexicographically
  N4  (--n ALLOWED) class restriction. For a flag (v,b) let z be the antipode of v in
      b and n(v,b) = number of b-neighbours q of z with vq in the same block as vz.
      Such q are points of the 5-cycle "link of v in the block of vz" that are not
      next to z on it (zq is in b, not in that block), so n(v,b) is 0, 1 or 2. N4 says
      that n(v,b) is in ALLOWED for every flag (v,b) with vz covered.

Why this is exact: by C2 a vertex of block b has 5 neighbours in b, and by C3+C4
every edge of b has exactly two common neighbours in b. So each neighbourhood in
b induces a 2-regular graph on 5 points, a 5-cycle. A graph that is locally C5 is
a disjoint union of icosahedra, and C5 leaves room for exactly one.
C5, C6 are implied for an unrelaxed instance and only help propagation. C7 holds
in every icosahedron with a[.,b] its unique antipodal matching, so it removes no
solution and adds none; it only helps propagation.
```
K_16, SAT enumeration, both design checkers, and proof that the enumeration is complete (LRAT, cake_lpr):
```
solutions: 2000, final status: UNSAT (enumeration complete)
n=16: 2000 distinct decompositions, every block passes both checkers
antipode of 0 in B0: {6: 200, 7: 200, 8: 200, 9: 200, 10: 200, 11: 200, 12: 200, 13: 200, 14: 200, 15: 200}
s UNSATISFIABLE
s VERIFIED UNSAT
step2/k16_blocked.lrat 13544997 bytes
```
K_16, brute force without SAT:
```
B0 candidates: 4100
edge-disjoint (B0,B1) pairs: 88750
solutions by antipode z of 0 in B0: 6:200 7:200 8:200 9:200 10:200 11:200 12:200 13:200 14:200 15:200
total (antipode free): 2000
with antipode = 6: 200
```
The known value 2000 is the count with the three pentagons fixed and the antipode of 0 left free. Fixing the antipode as well gives 200.

K_21 relaxed to 4 and 5 blocks, and planted packings:
```
step2/relaxed_k4.cnf: 12904 variables, 337884 clauses
s SATISFIABLE
n=21: 1 distinct decompositions, every block passes both checkers
antipode of 0 in B0: {7: 1}
planted graph with 120 edges: s SATISFIABLE
n=21: 1 distinct decompositions, every block passes both checkers
antipode of 0 in B0: {7: 1}
step2/relaxed_k5.cnf: 15745 variables, 369972 clauses
s SATISFIABLE
n=21: 1 distinct decompositions, every block passes both checkers
antipode of 0 in B0: {19: 1}
planted graph with 150 edges: s SATISFIABLE
n=21: 1 distinct decompositions, every block passes both checkers
antipode of 0 in B0: {19: 1}
```
K_21 relaxed to 6 blocks: no answer within the 25-minute limit (UNKNOWN). Whether 6 blocks fit is undecided, and this run is no evidence either way.

End-to-end test of the production files (`src/test_pipeline.py`). Random packings, found without SAT and without the encoder and then relabelled, are carried through the reduction to their cube and subcase. The CNF used in the run must accept them once the clauses demanding missing blocks or edges are removed. Controls must be rejected:
```
68 packings, cubes reached: 23 of 23, mismatches: 0
genuine packing accepted: ok: 180
same, only x fixed: ok: 68
edge removed: rejected: ok: 68
wrong subcase: rejected: ok: 68
```
Full-size test of the production files (`src/test_fullsize.py`): seven genuine icosahedra on 21 points with every vertex in exactly 4 blocks. Since this is not a decomposition, some edges are covered twice or not at all. Only clauses about those edges, or about flags outside the class of the cube, may be false:
```
files tested: 23 of 23, clauses: 24793353, structures: 152, mean number of badly covered edges: 37 of 210
false clauses without excuse: 0; remaining formula satisfiable: 152 of 152; clauses that held in no structure: 0
controls (one vertex in 5 blocks, one in 3) rejected: 152 of 152
planted encoder bugs caught: 16 of 16
```
Ordering constraint N3 on its own (`src/test_n3.py`):
```
N3: 120 clauses; 400 triples, every one has an accepted order; orders {'accepted': 400, 'rejected': 1200}, all as predicted
```
Constraint N4, two-sided unit test:
```
(A) 6 packings: violated clauses match the forbidden flags exactly; flags seen: {('01', 'allowed'): 109, ('01', 'forbidden'): 9, ('1', 'forbidden'): 63, ('1', 'allowed'): 55, ('12', 'forbidden'): 54, ('12', 'allowed'): 64}
(B) allowed=[0, 1]: packing found by solver, profile {1: 11, 0: 9}
(B) allowed=[1]: packing found by solver, profile {1: 18}
```

## 3. Certified UNSAT runs

Direct solving, 15 minutes per cube with LRAT logging, earlier encoding without C7 (timed out, so the cubes were split):
```
step3/bench/cube12.default.log:c UNKNOWN
step3/bench/cube12.default.log:c conflicts: 3833220 4340.18 per second 
step3/bench/cube12.default.log:c total process time since initialization: 883.26 seconds
step3/bench/cube12.unsat.log:c UNKNOWN
step3/bench/cube12.unsat.log:c conflicts: 4362347 4936.32 per second 
step3/bench/cube12.unsat.log:c total process time since initialization: 883.79 seconds
step3/bench/cube16.default.log:c UNKNOWN
step3/bench/cube16.default.log:c conflicts: 3914847 4439.75 per second 
step3/bench/cube16.default.log:c total process time since initialization: 881.83 seconds
step3/bench/cube16.unsat.log:c UNKNOWN
step3/bench/cube16.unsat.log:c conflicts: 4677316 5296.61 per second 
step3/bench/cube16.unsat.log:c total process time since initialization: 883.14 seconds
```
Each cube is split by the apexes q of the P1 pentagon edges 78, 89, 9-10 in B1, one case per orbit of Stab_H(B0). Coverage is certified on the formula without N4.
Machines: 7696 subcases ran on a laptop (i7-14650HX) and 894 on a shared server (Threadripper PRO 7965WX, Ubuntu 26.04), with the same scripts, CNF files, CaDiCaL and cake_lsr binaries (equal SHA-256, `logs/migration_to_server.md`). Solver times below mix the two machines.
Each proof was streamed from CaDiCaL into cake_lsr. Failed checks: 0. CNF/unit mismatches found by this audit: 0.

| cube | n | orbit | Stab | assignments | subcases | verified | coverage proof | solver core-h | slowest s | proof GB | done |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 2 | 400 | 10 | 509 | 114 | 114 | PASS | 11.23 | 992 | 130.9 | yes |
| 1 | 2 | 200 | 20 | 484 | 56 | 56 | PASS | 6.36 | 957 | 76.5 | yes |
| 2 | 2 | 2000 | 2 | 507 | 288 | 288 | PASS | 27.59 | 1254 | 324.2 | yes |
| 3 | 2 | 2000 | 2 | 531 | 306 | 306 | PASS | 22.96 | 799 | 274.1 | yes |
| 4 | 2 | 1000 | 4 | 531 | 161 | 161 | PASS | 14.05 | 828 | 168.9 | yes |
| 5 | 1 | 200 | 20 | 810 | 94 | 94 | PASS | 0.14 | 15 | 1.0 | yes |
| 6 | 1 | 2000 | 2 | 836 | 479 | 479 | PASS | 1.22 | 27 | 7.2 | yes |
| 7 | 1 | 2000 | 2 | 814 | 474 | 474 | PASS | 0.95 | 21 | 6.1 | yes |
| 8 | 1 | 2000 | 2 | 836 | 492 | 492 | PASS | 1.11 | 27 | 6.9 | yes |
| 9 | 1 | 2000 | 2 | 818 | 478 | 478 | PASS | 1.06 | 25 | 6.7 | yes |
| 10 | 1 | 2000 | 2 | 840 | 420 | 420 | PASS | 1.50 | 34 | 7.9 | yes |
| 11 | 1 | 2000 | 2 | 832 | 416 | 416 | PASS | 0.85 | 23 | 5.6 | yes |
| 12 | 1 | 4000 | 1 | 836 | 836 | 836 | PASS | 2.13 | 28 | 12.7 | yes |
| 13 | 1 | 2000 | 2 | 840 | 420 | 420 | PASS | 1.22 | 27 | 6.9 | yes |
| 14 | 1 | 2000 | 2 | 818 | 412 | 412 | PASS | 1.10 | 24 | 6.5 | yes |
| 15 | 1 | 2000 | 2 | 840 | 423 | 423 | PASS | 1.32 | 32 | 7.3 | yes |
| 16 | 0 | 20 | 200 | 1390 | 27 | 27 | PASS | 0.17 | 116 | 1.1 | yes |
| 17 | 0 | 500 | 8 | 1390 | 239 | 239 | PASS | 1.36 | 114 | 8.8 | yes |
| 18 | 0 | 1000 | 4 | 1390 | 355 | 355 | PASS | 1.72 | 80 | 11.4 | yes |
| 19 | 0 | 1000 | 4 | 1390 | 355 | 355 | PASS | 1.42 | 67 | 9.7 | yes |
| 20 | 0 | 1000 | 4 | 1390 | 355 | 355 | PASS | 1.79 | 97 | 11.8 | yes |
| 21 | 0 | 2000 | 2 | 1390 | 695 | 695 | PASS | 2.73 | 63 | 18.8 | yes |
| 22 | 0 | 2000 | 2 | 1390 | 695 | 695 | PASS | 3.21 | 94 | 21.3 | yes |
| all | | 35320 | | 21412 | 8590 | 8590 | 23/23 | 107.2 | 1254 | 1132 | |

Every subcase (time, proof size, checker result, proof and CNF hashes) is in `step3/cases.csv`.
Cross-check of sample cases with Kissat + drat-trim, and CaDiCaL + lrat-check:
```
cube 6 case 390: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 21 case 443: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 12 case 812: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 22 case 411: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 3 case 39: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 0 case 56: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 1 case 12: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 2 case 77: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
cube 4 case 95: cnf-hash ok, proof reproduced byte for byte, lrat-check: c VERIFIED, kissat exit 20, drat-trim: s VERIFIED
```
The cases of cubes 0-4 in this list were drawn at random from the server's cases and rechecked on the laptop.

## 4. What the result rests on, beyond the checker

1. The normalization (link pentagons, antipode 6, 23 orbits) and the orbit argument for subcases.
2. The class argument: cubes with n = 2 are refuted with no assumption; cubes with n = 0 assume no flag has n = 2; cubes with n = 1 assume every flag has n = 1. This is an addition to the original plan. It is valid because any flag can be moved to (0, B0) and n does not depend on labels. In a pilot, 11 subcases with n = 0 or 1 were also refuted without this assumption.
3. The encoder being a faithful translation (supported by the tests above, not formally proved).
4. The proofs themselves are not stored, because of their size. Each can be regenerated and compared with its recorded hash by `src/recheck_case.sh`.

## 5. Readiness for Phase 2 (Lean 4)

**Ready for the reduction, not yet for the certificates.** The non-existence result holds independently, so formalizing the reduction is justified. Connecting the certificates needs a decision first, because the proofs are very large.

What a Lean proof needs. Only the direction "a decomposition gives a satisfying assignment" matters; that locally-C5 graphs are icosahedra is not needed.

1. Normal form: every vertex lies in 4 blocks, its links are four 5-cycles on the other 20 vertices, and the antipode of 0 in B0 can be moved to 6.
2. Two finite tables, each entry with a group element as witness: 35320 blocks B0 to 23 representatives, and 21412 partial blocks B1 to 8590 representatives.
3. The three-stage class argument for n(v,b) (section 4, item 2).
4. A CNF generator with a proof that every decomposition in normal form satisfies its formula. Its output can be compared with the SHA-256 hashes recorded here.
5. The UNSAT facts: 23 coverage formulas (small proofs, stored in `step3/split3`) and 8590 subcases (1.13 TB of proofs, not stored).

Item 5 is the obstacle. The 925 subcases with n = 2 alone account for 975 GB, about 1.1 GB each. No Lean checker has been tried on any of these proofs. Two ways forward:

- (a) State the UNSAT facts in Lean as explicit hypotheses, and leave their verification to cake_lsr outside Lean. The trust boundary is then clear, but the theorem is conditional.
- (b) First make the proofs smaller, by a finer split or a stronger reduction for n = 2, so that a Lean LRAT checker can process them. This needs experiments, and success is not certain.

Recommendation: do items 1-4 with (a), and decide on (b) afterwards. Items 1-4 are needed either way.
