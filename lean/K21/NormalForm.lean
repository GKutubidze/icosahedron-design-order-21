import K21.Decomp
import Mathlib.Logic.Equiv.Fintype

/-!
# The normal form around a flag

For a vertex `v` of block `b` we rename points and blocks so that `v` becomes `0`, `b` becomes
block `0`, the links of `0` in blocks `0..3` become the 5-cycles `P_i = (5i+1, ..., 5i+5)`, and
the antipode of `0` in block `0` becomes `6`.
-/

namespace K21
open Finset

/-- Point `5i+1+j`, position `j` on the pentagon `P_i`. -/
def pt (i : Fin 4) (j : Fin 5) : Fin 21 := ⟨5 * i + 1 + j, by omega⟩

/-- Position `1+j` of an icosahedron (upper ring). -/
def up (j : Fin 5) : Fin 12 := ⟨1 + j, by omega⟩

/-- Blocks `0..3`. -/
def bl (i : Fin 4) : Fin 7 := ⟨i, by omega⟩

theorem up_injective : Function.Injective up := by decide
theorem bl_injective : Function.Injective bl := by decide
theorem up_ne_zero : ∀ j, (0 : Fin 12) ≠ up j := by decide
theorem icoAdj_zero_up : ∀ j, icoAdj 0 (up j) = true := by decide +kernel

/-- `0` and the points `pt i j` are all points, each exactly once. -/
def lab : Option (Fin 4 × Fin 5) → Fin 21
  | none => 0
  | some (i, j) => pt i j

theorem lab_bijective : Function.Bijective lab := by decide +kernel

/-- A decomposition in normal form. -/
structure NF (D : Dec) : Prop where
  /-- blocks `0..3` have their pole at point `0` ... -/
  pole : ∀ i, D.e (bl i) 0 = 0
  /-- ... and their upper ring on the pentagon `P_i`, in order -/
  ring : ∀ i j, D.e (bl i) (up j) = pt i j
  /-- the antipode of `0` in block `0` is `6` -/
  anti : D.e 0 11 = 6
  /-- blocks `4..6` miss point `0` -/
  off : ∀ b, (∀ i, b ≠ bl i) → ¬ D.Mem b 0

/-- An injective list of 4 blocks can be moved to blocks `0..3`. -/
theorem exists_perm_blocks (B : Fin 4 → Fin 7) (hB : Function.Injective B) :
    ∃ π : Equiv.Perm (Fin 7), ∀ i, π (bl i) = B i := by
  classical
  let f := (Equiv.ofInjective bl bl_injective).symm.trans (Equiv.ofInjective B hB)
  refine ⟨f.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem f _ (Set.mem_range_self i)]
  change ((Equiv.ofInjective B hB) ((Equiv.ofInjective bl bl_injective).symm
    (Equiv.ofInjective bl bl_injective i)) : Fin 7) = B i
  rw [Equiv.symm_apply_apply]; rfl

/-- **Normal form.** Every flag `(v, b)` of every decomposition can be moved to `(0, 0)`. -/
theorem exists_normal_form (D : Dec) (b : Fin 7) (v : Fin 21) (hv : D.Mem b v) :
    ∃ (D' : Dec) (σ : Equiv.Perm (Fin 21)) (π : Equiv.Perm (Fin 7)),
      D.Iso D' σ π ∧ σ v = 0 ∧ π b = 0 ∧ NF D' := by
  classical
  obtain ⟨i0, rfl⟩ := hv
  obtain ⟨hne, hnadj, -⟩ := (anti_iff i0 (anti i0)).2 rfl
  have hvz : D.e b i0 ≠ D.e b (anti i0) := fun h => hne (D.inj b h)
  -- the block of the edge between v and its antipode
  obtain ⟨b1, hb1⟩ := D.exists_block hvz
  have hbb1 : b1 ≠ b := by
    rintro rfl
    rw [D.adj_pos.1 hb1] at hnadj
    exact Bool.noConfusion hnadj
  -- the other two blocks at v
  have hS := D.four_blocks (D.e b i0)
  have hmb : b ∈ univ.filter fun c => D.Mem c (D.e b i0) := by simpa using ⟨i0, rfl⟩
  have hmb1 : b1 ∈ (univ.filter fun c => D.Mem c (D.e b i0)).erase b := by
    simpa using ⟨hbb1, hb1.mem_left⟩
  have h2 := card_erase_of_mem hmb1
  rw [card_erase_of_mem hmb, hS] at h2
  obtain ⟨b2, b3, h23, hpair⟩ := card_eq_two.1 h2
  have hmem : ∀ c, c ≠ b1 ∧ c ≠ b ∧ D.Mem c (D.e b i0) ↔ c = b2 ∨ c = b3 := by
    intro c
    have := Finset.ext_iff.1 hpair c
    simpa using this
  obtain ⟨h21, h20, i2, hi2⟩ := (hmem b2).2 (Or.inl rfl)
  obtain ⟨h31, h30, i3, hi3⟩ := (hmem b3).2 (Or.inr rfl)
  obtain ⟨i1, j1, hi1, hj1, hadj1⟩ := hb1
  obtain ⟨r1, hr1⟩ := aut_arc i1 j1 hadj1
  -- the four blocks at v, and how to read them
  let B : Fin 4 → Fin 7 := ![b, b1, b2, b3]
  let p : Fin 4 → Fin 12 := ![i0, i1, i2, i3]
  let r : Fin 4 → Fin 5 := ![0, r1, 0, 0]
  have hB : Function.Injective B := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [B]
  have hp : ∀ i, D.e (B i) (p i) = D.e b i0 := by
    intro i
    fin_cases i
    exacts [rfl, hi1, hi2, hi3]
  -- the new names, read backwards
  let g : Option (Fin 4 × Fin 5) → Fin 21
    | none => D.e b i0
    | some (i, j) => D.e (B i) (aut (p i) (r i) false (up j))
  have hadj : ∀ i j, D.Adj (B i) (D.e b i0) (g (some (i, j))) := by
    intro i j
    have h := aut_adj (p i) (r i) false 0 (up j)
    rw [aut_zero, icoAdj_zero_up] at h
    rw [← hp i]
    exact D.adj_pos.2 h
  have hg : Function.Injective g := by
    rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h
    · rfl
    · exact absurd h (hadj i' j').ne
    · exact absurd h.symm (hadj i j).ne
    · have h1 := hadj i j
      rw [h] at h1
      obtain rfl := hB (h1.block_unique (hadj i' j'))
      obtain rfl := up_injective (aut_injective _ _ _ (D.inj _ h))
      rfl
  have hgb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨hg, by simp⟩
  let σ := (Equiv.ofBijective g hgb).symm.trans (Equiv.ofBijective lab lab_bijective)
  have hσ : ∀ x, σ (g x) = lab x := by
    intro x
    have : (Equiv.ofBijective g hgb).symm (g x) = x := (Equiv.ofBijective g hgb).symm_apply_apply x
    simp [σ, this]
  obtain ⟨π, hπ⟩ := exists_perm_blocks B hB
  let α : Fin 7 → Fin 12 → Fin 12 := fun c =>
    if h : c.val < 4 then aut (p ⟨c, h⟩) (r ⟨c, h⟩) false else id
  have hα : ∀ i, α (bl i) = aut (p i) (r i) false := by intro i; simp [α, bl]
  have h1 : ∀ c i j, icoAdj (α c i) (α c j) = icoAdj i j := by
    intro c i j; by_cases h : c.val < 4 <;> simp [α, h, aut_adj]
  have h2 : ∀ c, Function.Injective (α c) := by
    intro c; by_cases h : c.val < 4
    · have : α c = aut (p ⟨c, h⟩) (r ⟨c, h⟩) false := by simp [α, h]
      rw [this]; exact aut_injective _ _ _
    · have : α c = id := by simp [α, h]
      rw [this]; exact Function.injective_id
  have he : ∀ i k, (D.relabel σ π.symm α h1 h2).e (bl i) k
      = σ (D.e (B i) (aut (p i) (r i) false k)) := by
    intro i k; simp [Dec.relabel, hπ, hα]
  refine ⟨D.relabel σ π.symm α h1 h2, σ, π.symm, D.relabel_iso σ π.symm α h1 h2,
    hσ none, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.symm_apply_eq]; exact (hπ 0).symm
  · intro i; rw [he, aut_zero, hp]; exact hσ none
  · intro i j; rw [he]; exact hσ (some (i, j))
  · have h3 : D.e (B 1) (aut (p 1) (r 1) false (up 0)) = D.e b (anti i0) := by
      rw [← hj1, ← hr1]; rfl
    have h4 := he 0 11
    rw [aut_pole] at h4
    refine h4.trans ?_
    change σ (D.e b (anti i0)) = 6
    rw [← h3]; exact hσ (some (1, 0))
  · intro c hc hm
    obtain ⟨c, rfl⟩ := π.symm.surjective c
    have hm' : D.Mem c (D.e b i0) := by
      have := (D.relabel_iso σ π.symm α h1 h2).mem (b := c) (v := D.e b i0)
      rw [show σ (D.e b i0) = 0 from hσ none] at this
      exact this.1 hm
    have : ∃ i, c = B i := by
      by_cases e0 : c = b
      · exact ⟨0, e0⟩
      by_cases e1 : c = b1
      · exact ⟨1, e1⟩
      rcases (hmem c).1 ⟨e1, e0, hm'⟩ with e | e
      exacts [⟨2, e⟩, ⟨3, e⟩]
    obtain ⟨i, rfl⟩ := this
    exact hc i (by rw [Equiv.symm_apply_eq, hπ])

end K21
