#!/usr/bin/env python3
"""Split every B0 cube by part of B1.

B1 contains 0, and its link there is the pentagon P1 = (6,7,8,9,10). Each pentagon
edge pq lies in exactly two triangles of B1: 0pq and one more, pq + apex. A subcase
fixes the apexes of the pentagon edges in EDGES[depth]. Those edge lists are mapped
to themselves by every element of H (H fixes 6, so it acts on P1 as the identity or
as the reflection 7<->10, 8<->9), so Stab_H(B0) acts on the apex assignments and one
representative per orbit is enough.

Coverage is not taken on trust from the enumeration below: for every cube we also
write a CNF "base formula and no listed assignment holds", whose unsatisfiability
(with checked proof) says that the full list of assignments is exhaustive.

Classes. n(0,B0) = |Q & P1| for the lower ring Q of B0 (see N4 in encode.py). Every
flag (v,b) of a decomposition can be moved to (0,B0), and n does not depend on labels:
  n = 2 cubes: refuted with no assumption            => no flag has n = 2
  n = 0 cubes: refuted assuming all n are in {0,1}   => no flag has n = 0
  n = 1 cubes: refuted assuming all n are 1          => no flag exists, contradiction
The base formulas contain N4 accordingly; the coverage formulas never use N4.

usage: split.py orbits.json depth outdir
"""
import json, os, sys
from step1_orbits import build_G, E, FORBIDDEN, b0_edges
from encode import encode

EDGES = {1: [(8, 9)], 2: [(6, 7), (6, 10)], 3: [(7, 8), (8, 9), (9, 10)],
         4: [(7, 8), (6, 7), (6, 10), (9, 10)], 5: [(6, 7), (7, 8), (8, 9), (9, 10), (6, 10)]}
P1 = {6, 7, 8, 9, 10}

def assignments(b0, pe):
    """All apex assignments that reuse no edge of B0 or of the pentagons P2, P3."""
    bad = set(b0) | FORBIDDEN
    free = lambda a, b: E(a, b) not in bad
    out = []
    def rec(qs):
        if len(qs) == len(pe):
            out.append(tuple(qs)); return
        p, r = pe[len(qs)]
        for q in range(1, 21):
            if q in P1 or q in qs or not free(p, q) or not free(r, q):
                continue
            # pentagon edges sharing a vertex have apexes joined in B1
            if all(free(q, qs[i]) for i in range(len(qs)) if set(pe[i]) & {p, r}):
                rec(qs + [q])
    rec([])
    return out

def main():
    orbits, depth, outdir = json.load(open(sys.argv[1])), int(sys.argv[2]), sys.argv[3]
    pe = EDGES[depth]
    os.makedirs(outdir, exist_ok=True)
    H = [g for g in build_G() if g[6] == 6]
    grand, result = 0, []
    for rep in orbits["reps"]:
        b0 = b0_edges(rep["q"])
        assert sorted(map(list, b0)) == rep["edges"]
        stab = [h for h in H if frozenset(E(h[a], h[b]) for a, b in b0) == b0]
        assert len(stab) == rep["stab"]
        allq = assignments(b0, pe)
        idx = {p: i for i, p in enumerate(pe)}
        act = lambda h, q: tuple(v for _, v in sorted(
            (idx[E(h[a], h[b])], h[q[i]]) for i, (a, b) in enumerate(pe)))
        todo, subs = set(allq), []
        for q in allq:
            if q not in todo:
                continue
            orb = {act(h, q) for h in stab}
            st = sum(act(h, q) == q for h in stab)
            assert orb <= todo and len(orb) * st == len(stab)
            todo -= orb
            subs.append(dict(apex=list(q), orbit=len(orb), stab=st))
        assert not todo and sum(s["orbit"] for s in subs) == len(allq) == len(set(allq))
        n = len(P1 & set(rep["q"]))
        allowed = {2: None, 0: {0, 1}, 1: {1}}[n]
        encode(21, cube=b0, sym=True, allowed=allowed)[0].write(f"{outdir}/base_{rep['index']:02d}.cnf")
        F, x, y, m, t, edges, k = encode(21, cube=b0, sym=True)
        lit = lambda q: [t[a, b, v] for (a, b), v in zip(pe, q)]
        for s in subs:
            s["units"] = lit(s["apex"])
        for q in allq:
            F.add(*[-l for l in lit(q)])
        F.write(f"{outdir}/cover_{rep['index']:02d}.cnf")
        result.append(dict(cube=rep["index"], n=n, allowed=sorted(allowed or {0, 1, 2}), stabB0=len(stab), assignments=len(allq), subcases=subs))
        grand += len(subs)
        print(f"cube {rep['index']:2d}: n={n} allowed={sorted(allowed or {0, 1, 2})}  |Stab_H(B0)|={len(stab):3d}  assignments={len(allq):5d}  orbits={len(subs):5d}  orbit sizes sum to total: True")
    json.dump(dict(depth=depth, edges=pe, cubes=result), open(f"{outdir}/split.json", "w"))
    print("total subcases:", grand)

if __name__ == "__main__":
    main()
