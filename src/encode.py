#!/usr/bin/env python3
"""SAT encoding of "K_n decomposes into icosahedra", normalized around vertex 0.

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
"""
import argparse, itertools, json

class CNF:
    def __init__(self):
        self.n, self.clauses = 0, []
    def var(self):
        self.n += 1
        return self.n
    def add(self, *lits):
        self.clauses.append(lits)
    def counter(self, lits, cap):
        """out[j] <-> at least j of lits are true, for j = 1..cap."""
        prev = {}
        for i, l in enumerate(lits, 1):
            cur = {}
            for j in range(1, min(i, cap) + 1):
                s = cur[j] = self.var()
                a, b = prev.get(j), prev.get(j - 1)      # a: >= j before, b: >= j-1 before
                # s <-> a or (l and b); a missing means false, b missing at j=1 means true
                if a: self.add(-a, s)
                self.add(*([-l, s] + ([-b] if j > 1 else [])))
                self.add(*([-s, l] + ([a] if a else [])))
                if j > 1: self.add(*([-s, b] + ([a] if a else [])))
            prev = cur
        return prev
    def write(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.n} {len(self.clauses)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in self.clauses)

def encode(n, k=None, relaxed=False, cube=None, sym=False, allowed=None):
    r = (n - 1) // 5
    if k is None:
        k = n * (n - 1) // 60
    F = CNF()
    V, B = range(n), range(k)
    edges = list(itertools.combinations(V, 2))
    x = {}
    for e in edges:
        for b in B:
            x[e, b] = x[(e[1], e[0]), b] = F.var()
    y = {}
    for u, v in edges:
        y[u, v] = y[v, u] = F.var()
    m = {(v, b): F.var() for v in V for b in B}
    t = {}
    for T in itertools.combinations(V, 3):
        w = F.var()
        for p in itertools.permutations(T):
            t[p] = w

    for e in edges:                                                        # C1
        F.add(*[x[e, b] for b in B], y[e])
        for b in B:
            F.add(-x[e, b], -y[e])
        for a, b in itertools.combinations(B, 2):
            F.add(-x[e, a], -x[e, b])
        if not relaxed:
            F.add(-y[e])

    for v in V:                                                            # C2
        for b in B:
            s = F.counter([x[(v, w), b] for w in V if w != v], 6)
            F.add(-s[6])
            F.add(-m[v, b], s[5])
            F.add(m[v, b], -s[1])

    for u, v, w in itertools.combinations(V, 3):                           # C3
        T, es = t[u, v, w], ((u, v), (u, w), (v, w))
        for e in es:
            F.add(-T, -y[e])
        for b in B:
            for e, f in itertools.permutations(es, 2):
                F.add(-T, -x[e, b], x[f, b])
            F.add(T, *[-x[e, b] for e in es])

    for u, v in edges:                                                     # C4
        ts = [t[u, v, w] for w in V if w not in (u, v)]
        for i in range(len(ts)):
            F.add(y[u, v], *(ts[:i] + ts[i + 1:]))          # at least 2
        for tri in itertools.combinations(ts, 3):           # at most 2
            F.add(*[-a for a in tri])

    for b in B:                                                            # C5
        s = F.counter([m[v, b] for v in V], 13)
        F.add(s[12])
        F.add(-s[13])

    for v in V:                                                            # C6
        for S in itertools.combinations(B, r + 1):
            F.add(*[-m[v, b] for b in S])
        if not relaxed:
            for S in itertools.combinations(B, k - r + 1):
                F.add(*[m[v, b] for b in S])

    a = {}                                                                 # C7
    for u, v in edges:
        for b in B:
            a[u, v, b] = a[v, u, b] = F.var()
    for v in V:
        for b in B:
            row = [a[v, w, b] for w in V if w != v]
            F.add(-m[v, b], *row)
            for p, q in itertools.combinations(row, 2):
                F.add(-p, -q)
    for u, v in edges:
        for b in B:
            A = a[u, v, b]
            F.add(-A, m[u, b])
            F.add(-A, m[v, b])
            F.add(-A, -x[(u, v), b])
            for w in V:
                if w not in (u, v):
                    F.add(-A, -x[(u, w), b], -x[(v, w), b])
                    F.add(-A, -m[w, b], x[(u, w), b], x[(v, w), b])

    for i in range(r):                                                     # N1
        p = [5 * i + j for j in range(1, 6)]
        for j in range(5):
            F.add(x[(0, p[j]), i])
            F.add(x[(p[j], p[(j + 1) % 5]), i])
    for b in range(r, k):
        F.add(-m[0, b])

    if cube is not None:                                                   # N2
        cube = {tuple(sorted(e)) for e in cube}
        for e in edges:
            F.add(x[e, 0] if e in cube else -x[e, 0])

    if sym:                                                                # N3
        for b in range(r, k - 1):                # row b >= row b+1
            eq = None                            # eq: rows agree so far
            for v in range(1, n):
                p, q = m[v, b], m[v, b + 1]
                pre = [] if eq is None else [-eq]
                F.add(*pre, p, -q)
                new = F.var()                    # eq and (p <-> q) -> new
                F.add(*pre, p, q, new)
                F.add(*pre, -p, -q, new)
                eq = new

    if allowed is not None:                                                # N4
        assert allowed in ({0, 1}, {1}, {1, 2})
        S, hv = {}, {}
        for v in V:
            for z, q in itertools.combinations([w for w in V if w != v], 2):
                c = S[v, z, q] = S[v, q, z] = F.var()
                F.add(-c, -y[v, z])
                F.add(-c, -y[v, q])
                for b in B:
                    F.add(-x[(v, z), b], -x[(v, q), b], c)
                    F.add(-c, -x[(v, z), b], x[(v, q), b])
                    F.add(-c, x[(v, z), b], -x[(v, q), b])
        for v, z in itertools.permutations(V, 2):
            for b in B:
                hs = []
                for q in V:
                    if q not in (v, z):
                        h = F.var()
                        F.add(-h, a[v, z, b])
                        F.add(-h, x[(z, q), b])
                        F.add(-h, S[v, z, q])
                        F.add(h, -a[v, z, b], -x[(z, q), b], -S[v, z, q])
                        hs.append(h)
                        hv[v, z, q, b] = h
                if 2 not in allowed:
                    for p, q in itertools.combinations(hs, 2):
                        F.add(-p, -q)
                if 0 not in allowed:
                    F.add(-a[v, z, b], y[v, z], *hs)
        F.n4 = dict(a=a, S=S, h=hv)
    return F, x, y, m, t, edges, k

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("-n", dest="n_", type=int, required=True)
    ap.add_argument("-k", type=int)
    ap.add_argument("--relaxed", action="store_true")
    ap.add_argument("--sym", action="store_true")
    ap.add_argument("--n", help="allowed values of n(v,b), e.g. 01 or 1")
    ap.add_argument("--orbits")
    ap.add_argument("--cube", type=int)
    a = ap.parse_args()
    cube = json.load(open(a.orbits))["reps"][a.cube]["edges"] if a.cube is not None else None
    F, *_ = encode(a.n_, a.k, a.relaxed, cube, a.sym, {int(c) for c in a.n} if a.n else None)
    F.write(a.out)
    print(f"{a.out}: {F.n} variables, {len(F.clauses)} clauses")

if __name__ == "__main__":
    main()
