#!/usr/bin/env python3
"""Step 1 (implementation A): admissible B0 blocks and their H-orbits for K_21.

Vertices: 0, and P_i = (5i+1, ..., 5i+5) for i = 0..3, read as 5-cycles.
In any decomposition of K_21 into 7 icosahedra, vertex 0 has degree 20 and lies
in 20/5 = 4 blocks B0..B3. Their links at 0 are 5-cycles that partition the
other 20 vertices, so after relabelling the link of 0 in B_i is P_i.

The antipode of 0 in B0 is neither 0 nor in P0, so it lies in P1+P2+P3. The
group G that preserves (0, cycle P0, {cycles P1,P2,P3}) is transitive on those
15 vertices, so the antipode is WLOG vertex 6. H is the stabilizer of 6 in G.

Everything is done by listing elements explicitly; nothing is assumed about |H|.
"""
import itertools, json, sys

def cyc(i):
    return [5 * i + j for j in range(1, 6)]

P = [cyc(i) for i in range(4)]

def E(a, b):
    return (a, b) if a < b else (b, a)

def cycle_edges(c):
    return [E(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]

PENT = [frozenset(cycle_edges(p)) for p in P]
FORBIDDEN = PENT[1] | PENT[2] | PENT[3]      # these edges belong to B1, B2, B3

# ---- group G and H, as explicit permutations of range(21) ------------------
DIHEDRAL = [tuple((s * j + r) % 5 for j in range(5)) for s in (1, -1) for r in range(5)]

def build_G():
    out = set()
    for d0 in DIHEDRAL:
        for target in itertools.permutations((1, 2, 3)):
            for ds in itertools.product(DIHEDRAL, repeat=3):
                g = [0] * 21
                for j in range(5):
                    g[P[0][j]] = P[0][d0[j]]
                    for k in range(3):
                        g[P[k + 1][j]] = P[target[k]][ds[k][j]]
                out.add(tuple(g))
    return out

# ---- B0 candidates ---------------------------------------------------------
def b0_edges(q):
    """Icosahedron: pole 0, upper ring P0, lower ring q, other pole 6.
    q[i] is joined to P0[i] and P0[i+1]."""
    up = P[0]
    es = [E(0, u) for u in up] + cycle_edges(up) + cycle_edges(q) + [E(6, x) for x in q]
    for i in range(5):
        es += [E(q[i], up[i]), E(q[i], up[(i + 1) % 5])]
    return frozenset(es)

def is_icosahedron(es):
    """Direct check: 30 edges, 12 vertices, each neighbourhood induces a C5."""
    adj = {}
    for a, b in es:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    if len(es) != 30 or len(adj) != 12:
        return False
    for v, nb in adj.items():
        if len(nb) != 5 or any(len(adj[u] & nb) != 2 for u in nb):
            return False       # 2-regular simple graph on 5 points is a C5
    return True

def main(out):
    G = build_G()
    H = [g for g in G if g[6] == 6]
    orbit6 = {g[6] for g in G}
    assert orbit6 == set(range(6, 21)), "G is not transitive on P1+P2+P3"
    assert len(G) == len(orbit6) * len(H)
    Hset = set(H)
    inv_ok = all(tuple(sorted(range(21), key=h.__getitem__)) in Hset for h in H)
    assert inv_ok
    for h in H:                                 # H preserves the normal form
        assert h[0] == 0 and h[6] == 6
        assert frozenset(E(h[a], h[b]) for a, b in PENT[0]) == PENT[0]
        assert frozenset(E(h[a], h[b]) for a, b in FORBIDDEN) == FORBIDDEN
    print(f"|G| = {len(G)}, |orbit of 6| = {len(orbit6)}, |H| = {len(H)}")

    B0 = {}
    for q in itertools.permutations(range(7, 21), 5):
        es = b0_edges(q)
        if es & FORBIDDEN:
            continue
        assert es not in B0
        B0[es] = q
    assert all(is_icosahedron(es) for es in B0)
    print(f"admissible B0 edge sets: {len(B0)}")

    # An edge set is determined by q, and h acts on q through the ring P0:
    # position i moves to the position whose two upper neighbours are h(P0[i]), h(P0[i+1]).
    pos = {E(P[0][i], P[0][(i + 1) % 5]): i for i in range(5)}
    def act(h, q):
        r = [0] * 5
        for i in range(5):
            r[pos[E(h[P[0][i]], h[P[0][(i + 1) % 5]])]] = h[q[i]]
        return tuple(r)

    todo = set(B0.values())
    reps, total = [], 0
    for q in sorted(todo):
        if q not in todo:
            continue
        images = [act(h, q) for h in H]
        orb = set(images)
        stab = [h for h, im in zip(H, images) if im == q]
        # the action on tuples is the action on edge sets
        es = b0_edges(q)
        for h in stab + H[:50]:
            assert frozenset(E(h[a], h[b]) for a, b in es) == b0_edges(act(h, q))
        assert orb <= todo, "orbit leaves the admissible set or meets an old orbit"
        assert len(orb) * len(stab) == len(H), "orbit-stabilizer failed"
        todo -= orb
        total += len(orb)
        reps.append(dict(index=len(reps), q=list(q), orbit=len(orb), stab=len(stab),
                         edges=sorted(map(list, es))))
    assert not todo and total == len(B0)
    for r in reps:
        print(f"  cube {r['index']:2d}  q={r['q']}  orbit={r['orbit']:5d}  |Stab|={r['stab']:3d}  product={r['orbit']*r['stab']}")
    print(f"orbits: {len(reps)}, orbit sizes sum to {total} = admissible count: {total == len(B0)}")
    json.dump(dict(H=len(H), admissible=len(B0), reps=reps), open(out, "w"), indent=1)

if __name__ == "__main__":
    main(sys.argv[1])
