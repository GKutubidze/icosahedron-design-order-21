#!/usr/bin/env python3
"""Check decompositions listed as true x variables (x[e,b] = 1 + k*index(e) + b).
Two checkers that share no code: (1) locally C5; (2) explicit isomorphism onto
an icosahedron built from coordinates. usage: check_designs.py n k file [--partial]"""
import itertools, sys
from collections import Counter

def checker1(es):
    adj = {}
    for a, b in es:
        adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    return (len(es) == 30 and len(adj) == 12 and
            all(len(N) == 5 and all(len(adj[u] & N) == 2 for u in N) for N in adj.values()))

PHI = (1 + 5 ** .5) / 2
PTS = [p for s in (1, -1) for t in (PHI, -PHI) for p in ((0, s, t), (s, t, 0), (t, 0, s))]
ICO = [[abs(sum((a - b) ** 2 for a, b in zip(p, q)) - 4) < 1e-9 for q in PTS] for p in PTS]
assert sum(map(sum, ICO)) == 60

def checker2(es):
    vs = sorted({v for e in es for v in e})
    S = {frozenset(e) for e in es}
    if len(vs) != 12 or len(S) != 30:
        return False
    def ext(f):
        i = len(f)
        if i == 12:
            return True
        return any(v not in f and all(ICO[i][j] == (frozenset((v, f[j])) in S) for j in range(i)) and ext(f + [v])
                   for v in vs)
    return ext([])

def main():
    n, k, partial = int(sys.argv[1]), int(sys.argv[2]), "--partial" in sys.argv
    edges = list(itertools.combinations(range(n), 2))
    seen, anti = set(), Counter()
    for line in open(sys.argv[3]):
        blocks = [set() for _ in range(k)]
        for x in map(int, line.split()):
            blocks[(x - 1) % k].add(edges[(x - 1) // k])
        assert all(checker1(b) for b in blocks) and all(checker2(b) for b in blocks)
        alle = [e for b in blocks for e in b]
        assert len(alle) == len(set(alle)) and (partial or set(alle) == set(edges))
        for i in range((n - 1) // 5):
            for j in range(5):
                a, c = 5 * i + 1 + j, 5 * i + 1 + (j + 1) % 5
                assert (0, a) in blocks[i] and (min(a, c), max(a, c)) in blocks[i]
        key = tuple(frozenset(b) for b in blocks)
        assert key not in seen
        seen.add(key)
        vs = {v for e in blocks[0] for v in e}
        z = [v for v in vs - {0} if (0, v) not in blocks[0]
             and not any((min(v, p), max(v, p)) in blocks[0] for p in range(1, 6))]
        assert len(z) == 1
        anti[z[0]] += 1
    print(f"n={n}: {len(seen)} distinct decompositions, every block passes both checkers")
    print("antipode of 0 in B0:", dict(sorted(anti.items())))

main()
