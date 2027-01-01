import K21.Statement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The icosahedron graph on `Fin 12`

Facts about the graph defined in `K21/Statement.lean`. Lower vertex `6+j` is joined to the upper vertices `1+j` and `1+(j+1)%5`; this is the
convention of `b0_edges` in `src/step1_orbits.py`.

Everything here is a finite check done by Lean's kernel.
-/

namespace K21

theorem icoAdj_symm : ∀ i j, icoAdj i j = icoAdj j i := by decide +kernel
theorem icoAdj_irrefl : ∀ i, icoAdj i i = false := by decide +kernel

/-- Every vertex has 5 neighbours. -/
theorem ico_degree : ∀ i, (Finset.univ.filter fun j => icoAdj i j = true).card = 5 := by
  decide +kernel

/-- Adjacent vertices have exactly 2 common neighbours. -/
theorem ico_common : ∀ i j, icoAdj i j = true →
    (Finset.univ.filter fun k => icoAdj i k = true ∧ icoAdj j k = true).card = 2 := by
  decide +kernel

/-- If `j` is a neighbour of `i`, exactly 2 neighbours of `i` are neither `j` nor next to `j`. -/
theorem ico_far_neighbours : ∀ i j, icoAdj i j = true →
    (Finset.univ.filter fun k => icoAdj i k = true ∧ k ≠ j ∧ icoAdj j k = false).card = 2 := by
  decide +kernel

/-- The antipodal map. -/
def anti : Fin 12 → Fin 12 := ![11, 8, 9, 10, 6, 7, 4, 5, 1, 2, 3, 0]

theorem anti_anti : ∀ i, anti (anti i) = i := by decide +kernel

/-- `anti i` is the only vertex other than `i` that is neither adjacent to `i` nor shares a
neighbour with `i`. -/
theorem anti_iff : ∀ i j,
    (i ≠ j ∧ icoAdj i j = false ∧ ∀ k, ¬(icoAdj i k = true ∧ icoAdj k j = true)) ↔ j = anti i := by
  decide +kernel

/-- Every other vertex is joined to `i` or to its antipode. -/
theorem ico_cover : ∀ i k, k ≠ i → k ≠ anti i → icoAdj i k = true ∨ icoAdj (anti i) k = true := by
  decide +kernel

/-- The neighbours of a vertex in cyclic order. -/
def ring : Fin 12 → Fin 5 → Fin 12 :=
  ![![1, 2, 3, 4, 5],
    ![0, 2, 6, 10, 5], ![0, 3, 7, 6, 1], ![0, 4, 8, 7, 2], ![0, 5, 9, 8, 3], ![0, 1, 10, 9, 4],
    ![11, 7, 2, 1, 10], ![11, 8, 3, 2, 6], ![11, 9, 4, 3, 7], ![11, 10, 5, 4, 8], ![11, 6, 1, 5, 9],
    ![6, 7, 8, 9, 10]]

/-- The 120 automorphisms: send the pole `0` to `i`, and the upper ring to the ring of `i`,
rotated by `r` and, if `s`, reversed. -/
def aut (i : Fin 12) (r : Fin 5) (s : Bool) : Fin 12 → Fin 12 :=
  let c : Fin 5 → Fin 12 := fun k => ring i (if s then r - k else r + k)
  ![i, c 0, c 1, c 2, c 3, c 4, anti (c 3), anti (c 4), anti (c 0), anti (c 1), anti (c 2), anti i]

/-- The adjacency matrix as a number, for faster checking. -/
def icoBits : Nat := 0x7c0a62d30a9894cc866133291950cb46503e

theorem icoAdj_eq_testBit : ∀ i j : Fin 12, icoAdj i j = icoBits.testBit (12 * i.val + j.val) := by
  decide +kernel

theorem aut_adj : ∀ i r s a b, icoAdj (aut i r s a) (aut i r s b) = icoAdj a b := by
  simp only [icoAdj_eq_testBit]
  decide +kernel

theorem aut_injective : ∀ i r s, Function.Injective (aut i r s) := by decide +kernel

theorem aut_zero (i r s) : aut i r s 0 = i := rfl
theorem aut_pole (i r s) : aut i r s 11 = anti i := rfl

/-- Every neighbour `j` of `i` is the image of position `1` under one of them. -/
theorem aut_arc : ∀ i j, icoAdj i j = true → ∃ r, aut i r false 1 = j := by decide +kernel

end K21
