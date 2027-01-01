import K21.Decomp

/-!
# The definitions are not vacuous: `K_16` has a decomposition

With the same `IsIcosahedron` and `Decomposes` as in the main theorem, the complete graph on 16
points does split into 4 icosahedra. The witness is the first solution found in Step 2
(`step2/k16_solutions.txt`).
-/

namespace K21

/-- The four blocks. Entry `i` of a block is the point at position `i` of the icosahedron. -/
def k16Blocks : Fin 4 → Fin 12 → Fin 16 :=
  ![![0, 1, 2, 3, 4, 5, 14, 10, 8, 15, 9, 12],
    ![0, 6, 7, 8, 9, 10, 12, 1, 13, 11, 5, 3],
    ![0, 11, 12, 13, 14, 15, 2, 4, 6, 3, 7, 9],
    ![1, 4, 10, 15, 6, 11, 7, 13, 2, 8, 14, 5]]

theorem k16Blocks_injective : ∀ b, Function.Injective (k16Blocks b) := by decide +kernel

/-- Points `u` and `v` are joined in block `b`. -/
def k16Adj (b : Fin 4) (u v : Fin 16) : Prop :=
  ∃ i j, k16Blocks b i = u ∧ k16Blocks b j = v ∧ icoAdj i j = true

instance (b u v) : Decidable (k16Adj b u v) := by unfold k16Adj; infer_instance

theorem k16Blocks_cover : ∀ u v, u ≠ v →
    ∃ b, k16Adj b u v ∧ ∀ c, k16Adj c u v → c = b := by decide +kernel

/-- `K_16` can be decomposed into 4 icosahedra. -/
theorem k16_decomposes : ∃ G : Fin 4 → SimpleGraph (Fin 16), Decomposes G := by
  refine ⟨fun b => Icosahedron.map (⟨k16Blocks b, k16Blocks_injective b⟩ : Fin 12 ↪ Fin 16),
    fun b => ⟨_, rfl⟩, fun u v huv => ?_⟩
  simp only [map_adj_iff]
  exact k16Blocks_cover u v huv

/-! Small checks that `Unsat` means what it says. -/

example : Unsat [[]] := fun ⟨_, h⟩ => by simpa using h [] (by simp)
example : Unsat [[1], [-1]] := fun ⟨_, h⟩ => by simp [Holds] at h
example : ¬ Unsat [] := fun h => h ⟨fun _ => True, by simp⟩
example : ¬ Unsat [[1, 2], [-1], [2, -3]] := fun h => h ⟨fun n => n = 2, by simp [Holds]⟩

end K21
