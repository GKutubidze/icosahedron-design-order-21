import K21.Decomp

/-!
# The class number `n(v, b)` of a flag

For a vertex `v` of block `b` with antipode `z` in `b`, `n(v, b)` counts the neighbours `q` of `z`
in `b` such that the edges `vq` and `vz` lie in the same block. This is the quantity restricted by
constraint N4 of `src/encode.py`. We show `n(v, b) ≤ 2` and that it does not depend on labels.
-/

namespace K21
open Finset

namespace Dec
variable (D : Dec) {b c : Fin 7} {u v w z : Fin 21} {i j : Fin 12}

/-- `u` and `v` are antipodal in block `b`: distinct vertices of `b`, neither joined in `b` nor
with a common neighbour in `b`. -/
def Anti (b : Fin 7) (u v : Fin 21) : Prop :=
  D.Mem b u ∧ D.Mem b v ∧ u ≠ v ∧ ¬ D.Adj b u v ∧ ∀ w, ¬(D.Adj b u w ∧ D.Adj b w v)

theorem anti_pos : D.Anti b (D.e b i) (D.e b j) ↔ j = anti i := by
  rw [← anti_iff]
  constructor
  · rintro ⟨-, -, h1, h2, h3⟩
    refine ⟨fun h => h1 (by rw [h]), ?_, fun k hk => h3 (D.e b k) ?_⟩
    · simpa [D.adj_pos] using h2
    · simpa [D.adj_pos] using hk
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨i, rfl⟩, ⟨j, rfl⟩, fun h => h1 (D.inj b h), ?_, ?_⟩
    · simpa [D.adj_pos] using h2
    · rintro w ⟨hw, hw'⟩
      obtain ⟨k, rfl⟩ := hw.mem_right
      exact h3 k ⟨D.adj_pos.1 hw, D.adj_pos.1 hw'⟩

/-- Every vertex of a block has exactly one antipode there. -/
theorem existsUnique_anti (h : D.Mem b v) : ∃! z, D.Anti b v z := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨D.e b (anti i), D.anti_pos.2 rfl, fun z hz => ?_⟩
  obtain ⟨j, rfl⟩ := hz.2.1
  rw [D.anti_pos.1 hz]

/-- The points counted by `n(v, b)`. -/
def NPoint (b : Fin 7) (v q : Fin 21) : Prop :=
  ∃ z c, D.Anti b v z ∧ D.Adj b z q ∧ D.Adj c v z ∧ D.Adj c v q

open scoped Classical in
/-- The class number `n(v, b)`. -/
noncomputable def n (b : Fin 7) (v : Fin 21) : ℕ := (univ.filter (D.NPoint b v)).card

/-- `n(v, b) ∈ {0, 1, 2}`. Such a `q` lies on the 5-cycle "link of `v` in the block of `vz`" and is
neither `z` nor next to `z` there, because `zq` belongs to `b`. Only 2 points are left. -/
theorem n_le_two (b : Fin 7) (v : Fin 21) : D.n b v ≤ 2 := by
  classical
  by_cases hv : D.Mem b v
  · obtain ⟨z, hz, hzu⟩ := D.existsUnique_anti hv
    obtain ⟨c, hc⟩ := D.exists_block hz.2.2.1
    have hbc : b ≠ c := by rintro rfl; exact hz.2.2.2.1 hc
    obtain ⟨i, j, hi, hj, hij⟩ := id hc
    rw [← ico_far_neighbours i j hij, ← card_image_of_injective _ (D.inj c)]
    refine card_le_card fun q hq => ?_
    obtain ⟨z', c', hz', hzq, hvz', hvq⟩ := (mem_filter.1 hq).2
    obtain rfl := hzu z' hz'
    obtain rfl := hc.block_unique hvz'
    obtain ⟨k, rfl⟩ := hvq.mem_right
    refine mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩, rfl⟩
    · rw [← hi] at hvq; exact D.adj_pos.1 hvq
    · rintro rfl; exact hzq.ne hj.symm
    · by_contra h
      have h' : D.Adj c (D.e c j) (D.e c k) := D.adj_pos.2 (by simpa using h)
      rw [hj] at h'
      exact hbc (hzq.block_unique h')
  · have : univ.filter (D.NPoint b v) = ∅ := by
      refine filter_eq_empty_iff.2 fun q _ hq => ?_
      obtain ⟨z, c, hz, -⟩ := hq
      exact hv hz.1
    simp [n, this]

theorem n_cases (b : Fin 7) (v : Fin 21) : D.n b v = 0 ∨ D.n b v = 1 ∨ D.n b v = 2 := by
  have := D.n_le_two b v; omega

/-! ### Independence of labels -/

variable {D} {D' : Dec} {σ : Equiv.Perm (Fin 21)} {π : Equiv.Perm (Fin 7)}

theorem Iso.anti (h : Iso D D' σ π) : D'.Anti (π b) (σ u) (σ v) ↔ D.Anti b u v := by
  unfold Anti
  rw [h.mem, h.mem, h, σ.injective.ne_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, fun w hw => h5 (σ w) ⟨(h _ _ _).2 hw.1, (h _ _ _).2 hw.2⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun w hw => ?_⟩
    obtain ⟨w, rfl⟩ := σ.surjective w
    exact h5 w ⟨(h _ _ _).1 hw.1, (h _ _ _).1 hw.2⟩

theorem Iso.nPoint (h : Iso D D' σ π) {q : Fin 21} :
    D'.NPoint (π b) (σ v) (σ q) ↔ D.NPoint b v q := by
  constructor
  · rintro ⟨z, c, h1, h2, h3, h4⟩
    obtain ⟨z, rfl⟩ := σ.surjective z
    obtain ⟨c, rfl⟩ := π.surjective c
    exact ⟨z, c, h.anti.1 h1, (h _ _ _).1 h2, (h _ _ _).1 h3, (h _ _ _).1 h4⟩
  · rintro ⟨z, c, h1, h2, h3, h4⟩
    exact ⟨σ z, π c, h.anti.2 h1, (h _ _ _).2 h2, (h _ _ _).2 h3, (h _ _ _).2 h4⟩

/-- `n(v, b)` does not depend on the names of points and blocks. -/
theorem Iso.n_eq (h : Iso D D' σ π) (b : Fin 7) (v : Fin 21) : D'.n (π b) (σ v) = D.n b v := by
  classical
  unfold n
  symm
  refine card_bij (fun q _ => σ q) ?_ ?_ ?_
  · intro q hq; simpa [h.nPoint] using hq
  · intro q _ q' _ hqq; exact σ.injective hqq
  · intro q hq
    obtain ⟨q, rfl⟩ := σ.surjective q
    exact ⟨q, by simpa [h.nPoint] using hq, rfl⟩

end Dec
end K21
