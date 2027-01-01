import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# The definitions behind the main theorem

Everything needed to read `k21_no_icosahedron_decomposition` (in `K21/Main.lean`), except the
formulas themselves, which are in `K21/Encoder.lean` and `K21/Data.lean`.
-/

namespace K21

/-- The 30 edges of the icosahedron: pole `0`, upper ring `1..5`, lower ring `6..10`, and the
other pole `11`. -/
def icoEdges : List (Fin 12 × Fin 12) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5),
   (1,2), (2,3), (3,4), (4,5), (5,1),
   (1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (4,9), (5,9), (5,10), (1,10),
   (6,7), (7,8), (8,9), (9,10), (10,6),
   (11,6), (11,7), (11,8), (11,9), (11,10)]

/-- `i` and `j` are joined in the icosahedron. -/
def icoAdj (i j : Fin 12) : Bool := icoEdges.contains (i, j) || icoEdges.contains (j, i)

/-- The icosahedron graph. -/
def Icosahedron : SimpleGraph (Fin 12) where
  Adj i j := icoAdj i j = true
  symm := ⟨fun i j h => by rw [icoAdj, Bool.or_comm]; exact h⟩
  loopless := ⟨by decide +kernel⟩

/-- `G` is a copy of the icosahedron on 12 of the `n` points. -/
def IsIcosahedron {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin 12 ↪ Fin n, G = Icosahedron.map f

/-- The `k` graphs `G b` are icosahedra, and every edge of the complete graph on `n` points lies
in exactly one of them. -/
def Decomposes {n k : ℕ} (G : Fin k → SimpleGraph (Fin n)) : Prop :=
  (∀ b, IsIcosahedron (G b)) ∧ ∀ u v, u ≠ v → ∃! b, (G b).Adj u v

/-- A formula in conjunctive normal form, as in a DIMACS file: a list of clauses, each a list of
literals. The literal `v > 0` stands for variable number `v`, and `-v` for its negation. -/
abbrev CNF := List (List ℤ)

/-- The literal `l` is true under the assignment `τ`. -/
def Holds (τ : ℕ → Prop) (l : ℤ) : Prop := (0 < l ∧ τ l.natAbs) ∨ (l < 0 ∧ ¬ τ l.natAbs)

/-- No assignment makes at least one literal of every clause true. -/
def Unsat (F : CNF) : Prop := ¬ ∃ τ : ℕ → Prop, ∀ C ∈ F, ∃ l ∈ C, Holds τ l

end K21
