import K21.Data

/-!
# The CNF encoder

A Lean version of `encode()` in `src/encode.py` for `n = 21`, `k = 7`, `r = 4`, with the options
used in Step 3: fixed first block (N2), ordered blocks 4, 5, 6 (N3) and, for the cubes with class
number 0 or 1, the class restriction (N4). It lists the same clauses in the same order, with the
same variable numbers; `check_hashes.py` confirms this on the actual files.

Only core Lean is used, so that the same definitions compile to a small program.
-/

namespace K21.Enc

/-! ### Lists -/

/-- `itertools.combinations(l, 2)`. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l

/-- `itertools.combinations(l, 3)`. -/
def triples {α : Type} : List α → List (α × α × α)
  | [] => []
  | a :: l => (pairs l).map (fun p => (a, p)) ++ triples l

/-- `itertools.combinations(l, k)`. -/
def combos {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (combos k l).map (fun c => a :: c) ++ combos (k + 1) l

/-- The 21 points. -/
def V : List (Fin 21) := List.finRange 21

/-- The 7 blocks. -/
def B : List (Fin 7) := List.finRange 7

/-! ### Variable numbers -/

/-- Number of the pair `{u, v}` in `pairs V`. -/
def eix (u v : Nat) : Nat := min u v * (41 - min u v) / 2 + (max u v - min u v - 1)

/-- Number of the triple `{u, v, w}` in `triples V`. -/
def tix (u v w : Nat) : Nat :=
  let a := min u (min v w)
  let c := max u (max v w)
  let b := u + v + w - a - c
  (1330 - (21 - a) * (20 - a) * (19 - a) / 6)
    + ((20 - a) * (19 - a) / 2 - (21 - b) * (20 - b) / 2) + (c - b - 1)

/-- Number of the counter output "at least `j` of the first `i`", `1 ≤ j ≤ min i cap`. -/
def cix (cap i j : Nat) : Nat :=
  (if i ≤ cap then i * (i - 1) / 2 else cap * (cap + 1) / 2 + (i - 1 - cap) * cap) + (j - 1)

/-- Position of `w` among the points other than `v`. -/
def skip (v w : Nat) : Nat := if v < w then w - 1 else w

/-- Number of the pair `{z, q}` among the 190 pairs of points other than `v`. -/
def six (v z q : Nat) : Nat :=
  let a := min (skip v z) (skip v q)
  let b := max (skip v z) (skip v q)
  a * (39 - a) / 2 + (b - a - 1)

/-- Position of `q` among the points other than `v` and `z`. -/
def skip2 (v z q : Nat) : Nat := q - (if v < q then 1 else 0) - (if z < q then 1 else 0)

/-- `x[uv,b]`: the edge `uv` lies in block `b`. -/
def x (u v b : Nat) : Int := (1 + 7 * eix u v + b : Nat)
/-- `y[uv]`: the edge `uv` is uncovered (always false here). -/
def y (u v : Nat) : Int := (1471 + eix u v : Nat)
/-- `m[v,b]`: the point `v` lies in block `b`. -/
def m (v b : Nat) : Int := (1681 + (7 * v + b) : Nat)
/-- `t[uvw]`: the triangle `uvw` has all three edges in one block. -/
def t (u v w : Nat) : Int := (1828 + tix u v w : Nat)
/-- Counter of C2: at least `j` of the first `i` edges at `v` lie in block `b`. -/
def s2 (v b i j : Nat) : Int := (3158 + 105 * (7 * v + b) + cix 6 i j : Nat)
/-- Counter of C5: at least `j` of the first `i` points lie in block `b`. -/
def s5 (b i j : Nat) : Int := (18593 + 195 * b + cix 13 i j : Nat)
/-- `a[uv,b]`: `u` and `v` are antipodal in block `b`. -/
def a (u v b : Nat) : Int := (19958 + 7 * eix u v + b : Nat)
/-- N3: blocks `b` and `b+1` contain the same points among `1..v`. -/
def e (b v : Nat) : Int := (21428 + 20 * (b - 4) + (v - 1) : Nat)
/-- `S[v,{z,q}]`: the edges `vz` and `vq` lie in one block. -/
def S (v z q : Nat) : Int := (21468 + 190 * v + six v z q : Nat)
/-- `h[v,z,q,b]`: `z` is the antipode of `v` in `b`, `zq` lies in `b`, and `S[v,{z,q}]`. -/
def h (v z q b : Nat) : Int :=
  (25458 + 19 * (7 * (20 * v + skip v z) + b) + skip2 v z q : Nat)

/-! ### Clauses -/

/-- Sequential counter: `s i j` means "at least `j` of the first `i` literals are true". -/
def counter (s : Nat → Nat → Int) (cap : Nat) (lits : List Int) : List (List Int) :=
  lits.zipIdx.flatMap fun (l, i) =>                     -- `i` literals come before `l`
    (List.range (min (i + 1) cap)).flatMap fun j' =>
      let j := j' + 1
      let new := s (i + 1) j
      let old := if j ≤ i then [s i j] else []           -- "at least j" already before `l`
      old.map (fun o => [-o, new])
        ++ [[-l, new] ++ if 1 < j then [-s i (j - 1)] else []]
        ++ [[-new, l] ++ old]
        ++ if 1 < j then [[-new, s i (j - 1)] ++ old] else []

/-- C1: every edge is in exactly one block. -/
def C1 : List (List Int) := (pairs V).flatMap fun (u, v) =>
  [B.map (fun (b : Fin 7) => x u v b) ++ [y u v]]
    ++ B.map (fun (b : Fin 7) => [-x u v b, -y u v])
    ++ (pairs B).map (fun (b, c) => [-x u v b, -x u v c])
    ++ [[-y u v]]

/-- C2: in block `b` the point `v` has 5 neighbours if `m[v,b]`, else none. -/
def C2 : List (List Int) := V.flatMap fun (v : Fin 21) => B.flatMap fun (b : Fin 7) =>
  counter (s2 v b) 6 ((V.filter (· ≠ v)).map fun (w : Fin 21) => x v w b)
    ++ [[-s2 v b 20 6], [-m v b, s2 v b 20 5], [m v b, -s2 v b 20 1]]

/-- C3: `t[uvw]` holds iff the three edges lie in a common block. -/
def C3 : List (List Int) := (triples V).flatMap fun (u, v, w) =>
  [[-t u v w, -y u v], [-t u v w, -y u w], [-t u v w, -y v w]]
    ++ B.flatMap fun (b : Fin 7) =>
      [[-t u v w, -x u v b, x u w b], [-t u v w, -x u v b, x v w b],
       [-t u v w, -x u w b, x u v b], [-t u v w, -x u w b, x v w b],
       [-t u v w, -x v w b, x u v b], [-t u v w, -x v w b, x u w b],
       [t u v w, -x u v b, -x u w b, -x v w b]]

/-- C4: every edge is in exactly two triangles with `t` true. -/
def C4 : List (List Int) := (pairs V).flatMap fun (u, v) =>
  let ts := (V.filter fun (w : Fin 21) => w ≠ u ∧ w ≠ v).map fun (w : Fin 21) => t u v w
  (List.range ts.length).map (fun i => y u v :: ts.eraseIdx i)
    ++ (triples ts).map fun (p, q, r) => [-p, -q, -r]

/-- C5: every block has exactly 12 points. -/
def C5 : List (List Int) := B.flatMap fun (b : Fin 7) =>
  counter (s5 b) 13 (V.map fun (v : Fin 21) => m v b) ++ [[s5 b 21 12], [-s5 b 21 13]]

/-- C6: every point is in exactly 4 blocks. -/
def C6 : List (List Int) := V.flatMap fun (v : Fin 21) =>
  (combos 5 B).map (fun S => S.map fun (b : Fin 7) => -m v b)
    ++ (combos 4 B).map (fun S => S.map fun (b : Fin 7) => m v b)

/-- C7: antipodes. -/
def C7 : List (List Int) :=
  (V.flatMap fun (v : Fin 21) => B.flatMap fun (b : Fin 7) =>
    let row := (V.filter (· ≠ v)).map fun (w : Fin 21) => a v w b
    [-m v b :: row] ++ (pairs row).map fun (p, q) => [-p, -q])
  ++ (pairs V).flatMap fun (u, v) => B.flatMap fun (b : Fin 7) =>
    [[-a u v b, m u b], [-a u v b, m v b], [-a u v b, -x u v b]]
      ++ (V.filter fun (w : Fin 21) => w ≠ u ∧ w ≠ v).flatMap fun (w : Fin 21) =>
        [[-a u v b, -x u w b, -x v w b], [-a u v b, -m w b, x u w b, x v w b]]

/-- N1: for `i < 4` the link of `0` in block `i` is the 5-cycle `5i+1, ..., 5i+5`; the blocks
`4, 5, 6` miss the point `0`. -/
def N1 : List (List Int) :=
  ((List.range 4).flatMap fun i => (List.range 5).flatMap fun j =>
    [[x 0 (5 * i + 1 + j) i], [x (5 * i + 1 + j) (5 * i + 1 + (j + 1) % 5) i]])
  ++ [[-m 0 4], [-m 0 5], [-m 0 6]]

/-- The edges of the icosahedron with poles `0`, `6`, upper ring `1..5` and lower ring `q`, where
`q[i]` is joined to `i+1` and to the next point of the upper ring. -/
def b0Edges (q : List Nat) : List (Nat × Nat) :=
  (List.range 5).flatMap fun i =>
    let u := i + 1
    let u' := (i + 1) % 5 + 1
    let w := q.getD i 0
    let w' := q.getD ((i + 1) % 5) 0
    [(0, u), (u, u'), (w, w'), (6, w), (w, u), (w, u')]

/-- N2: block 0 is exactly the given block. -/
def N2 (q : List Nat) : List (List Int) := (pairs V).map fun (u, v) =>
  [if (b0Edges q).contains (u.val, v.val) || (b0Edges q).contains (v.val, u.val)
    then x u v 0 else -x u v 0]

/-- N3: the rows `m[1..20, b]` of blocks 4, 5, 6 are in decreasing lexicographic order. -/
def N3 : List (List Int) := [4, 5].flatMap fun b => (List.range 20).flatMap fun v' =>
  let v := v' + 1
  let p := m v b
  let q := m v (b + 1)
  let pre := if v = 1 then [] else [-e b (v - 1)]
  [pre ++ [p, -q], pre ++ [p, q, e b v], pre ++ [-p, -q, e b v]]

/-- N4: for every flag `(v, b)` the class number `n(v,b)` is not 2, and, if `no0`, not 0. -/
def N4 (no0 : Bool) : List (List Int) :=
  (V.flatMap fun (v : Fin 21) => (pairs (V.filter (· ≠ v))).flatMap fun (z, q) =>
    [[-S v z q, -y v z], [-S v z q, -y v q]]
      ++ B.flatMap fun (b : Fin 7) =>
        [[-x v z b, -x v q b, S v z q], [-S v z q, -x v z b, x v q b],
         [-S v z q, x v z b, -x v q b]])
  ++ V.flatMap fun (v : Fin 21) => (V.filter (· ≠ v)).flatMap fun (z : Fin 21) => B.flatMap fun (b : Fin 7) =>
    let qs := V.filter fun (q : Fin 21) => q ≠ v ∧ q ≠ z
    (qs.flatMap fun (q : Fin 21) =>
      [[-h v z q b, a v z b], [-h v z q b, x z q b], [-h v z q b, S v z q],
       [h v z q b, -a v z b, -x z q b, -S v z q]])
      ++ (pairs (qs.map fun (q : Fin 21) => h v z q b)).map (fun (p, q) => [-p, -q])
      ++ if no0 then [[-a v z b, y v z] ++ qs.map fun (q : Fin 21) => h v z q b] else []

end K21.Enc

namespace K21

open Enc

/-- Class number `n(0, B0)` of cube `c`: the number of points of its ring among `8`, `9`. -/
def cls (c : Fin 23) : Nat := ((rep c).filter fun q => q == 8 || q == 9).length

/-- The formula `step3/split3/base_c.cnf`. -/
def base (c : Fin 23) : List (List Int) :=
  C1 ++ C2 ++ C3 ++ C4 ++ C5 ++ C6 ++ C7 ++ N1 ++ N2 (rep c) ++ N3
    ++ if cls c = 2 then [] else N4 (no0 := cls c = 1)

/-- In block 1, the pentagon edges `78`, `89`, `9-10` have the apexes `q.1`, `q.2.1`, `q.2.2`. -/
def units (q : Nat × Nat × Nat) : List (List Int) :=
  [[t 7 8 q.1], [t 8 9 q.2.1], [t 9 10 q.2.2]]

/-- **The formula of subcase `q` of cube `c`.** -/
def formula (c : Fin 23) (q : Nat × Nat × Nat) : List (List Int) := base c ++ units q

/-- Number of variables of `formula c q`. -/
def nvars (c : Fin 23) : Nat := if cls c = 2 then 21467 else 81317

/-- The text of a formula in DIMACS format. -/
def dimacs (nvars : Nat) (F : List (List Int)) : String :=
  F.foldl (fun out C => C.foldl (fun out l => out ++ toString l ++ " ") out ++ "0\n")
    s!"p cnf {nvars} {F.length}\n"

end K21
