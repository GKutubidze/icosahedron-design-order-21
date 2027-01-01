import K21.ClassNumber
import K21.NormalForm
import K21.Table

/-!
# The symmetries of the normal form

A symmetry turns each pentagon `P_i` (rotation `r_i`, reversal `s_i`), keeps the point `6` of `P_1`
and may exchange `P_2` and `P_3`. Its permutation of the points is `Sym.g`. Every symmetry moves a
decomposition in normal form to another one (`NF.act`). `K21/Group.lean` shows that these
permutations are the group `H` of order 4000.
-/

namespace K21
open Finset

/-- Position `6+j` of an icosahedron (lower ring). -/
def low (j : Fin 5) : Fin 12 := ⟨6 + j, by omega⟩

/-- Rotation by `r`, and reversal if `s`, of the five positions of a pentagon. -/
def dih (r : Fin 5) (s : Bool) (k : Fin 5) : Fin 5 := if s then r - k else r + k

/-- The effect of the same motion of the upper ring on the lower ring. -/
def dihLow (r : Fin 5) (s : Bool) (j : Fin 5) : Fin 5 := if s then r - j - 1 else r + j

theorem dih_injective : ∀ r s, Function.Injective (dih r s) := by decide +kernel
theorem dih_zero : ∀ s, dih 0 s 0 = 0 := by decide
theorem aut_up : ∀ r s k, aut 0 r s (up k) = up (dih r s k) := by decide +kernel
theorem aut_low : ∀ r s k, aut 0 r s (low k) = low (dihLow r s k) := by decide +kernel

/-- A symmetry of the normal form. -/
structure Sym where
  r : Fin 4 → Fin 5
  s : Fin 4 → Bool
  /-- are `P_2` and `P_3` exchanged? -/
  sw : Bool
  /-- the point `6` stays fixed -/
  fix : r 1 = 0

namespace Sym
variable (h : Sym)

/-- The permutation of the four pentagons. -/
def p : Equiv.Perm (Fin 4) := if h.sw then Equiv.swap 2 3 else 1

theorem p_zero : h.p 0 = 0 := by unfold p; split <;> decide
theorem p_one : h.p 1 = 1 := by unfold p; split <;> decide

/-- The permutation of the points, on labels. -/
def f : Option (Fin 4 × Fin 5) → Option (Fin 4 × Fin 5)
  | none => none
  | some (i, k) => some (h.p i, dih (h.r i) (h.s i) k)

theorem f_injective : Function.Injective h.f := by
  rintro (_ | ⟨i, k⟩) (_ | ⟨i', k'⟩) e
  · rfl
  · simp [f] at e
  · simp [f] at e
  · simp only [f, Option.some.injEq, Prod.mk.injEq] at e
    obtain rfl := h.p.injective e.1
    rw [dih_injective _ _ e.2]

/-- The permutation of the points: position `k` of `P_i` goes to position `dih r_i s_i k` of
`P_(p i)`, and `0` stays fixed. -/
noncomputable def g : Equiv.Perm (Fin 21) :=
  (Equiv.ofBijective lab lab_bijective).symm.trans
    ((Equiv.ofBijective h.f (Finite.injective_iff_bijective.1 h.f_injective)).trans
      (Equiv.ofBijective lab lab_bijective))

theorem g_lab (x) : h.g (lab x) = lab (h.f x) := by
  have : (Equiv.ofBijective lab lab_bijective).symm (lab x) = x :=
    (Equiv.ofBijective lab lab_bijective).symm_apply_apply x
  simp [g, this]

theorem g_zero : h.g 0 = 0 := h.g_lab none
theorem g_pt (i k) : h.g (pt i k) = pt (h.p i) (dih (h.r i) (h.s i) k) := h.g_lab (some (i, k))
theorem g_six : h.g 6 = 6 := by
  have := h.g_pt 1 0
  rw [h.p_one, h.fix, dih_zero] at this
  exact this

end Sym

/-- **Action on normal forms.** A symmetry `h` turns a decomposition `D` in normal form into another
one, `D'`. The blocks `0..3` of `D'` are described by the last formula. -/
theorem NF.act {D : Dec} (hD : NF D) (h : Sym) :
    ∃ (D' : Dec) (π : Equiv.Perm (Fin 7)), D.Iso D' h.g.symm π ∧ π 0 = 0 ∧ NF D' ∧
      ∀ i k, h.g (D'.e (bl i) k) = D.e (bl (h.p i)) (aut 0 (h.r i) (h.s i) k) := by
  let π : Equiv.Perm (Fin 7) := if h.sw then Equiv.swap 2 3 else 1
  have hπ : ∀ i, π.symm (bl i) = bl (h.p i) := by
    intro i; unfold π Sym.p; split <;> revert i <;> decide
  have hπ0 : π 0 = 0 := by unfold π; split <;> decide
  let α : Fin 7 → Fin 12 → Fin 12 := fun c =>
    if hc : c.val < 4 then aut 0 (h.r ⟨c, hc⟩) (h.s ⟨c, hc⟩) else id
  have hα : ∀ i, α (bl i) = aut 0 (h.r i) (h.s i) := by intro i; simp [α, bl]
  have h1 : ∀ c i j, icoAdj (α c i) (α c j) = icoAdj i j := by
    intro c i j; by_cases hc : c.val < 4 <;> simp [α, hc, aut_adj]
  have h2 : ∀ c, Function.Injective (α c) := by
    intro c; by_cases hc : c.val < 4
    · have : α c = aut 0 (h.r ⟨c, hc⟩) (h.s ⟨c, hc⟩) := by simp [α, hc]
      rw [this]; exact aut_injective _ _ _
    · have : α c = id := by simp [α, hc]
      rw [this]; exact Function.injective_id
  have he : ∀ i k, h.g ((D.relabel h.g.symm π α h1 h2).e (bl i) k)
      = D.e (bl (h.p i)) (aut 0 (h.r i) (h.s i) k) := by
    intro i k; simp [Dec.relabel, hπ, hα]
  refine ⟨D.relabel h.g.symm π α h1 h2, π, D.relabel_iso _ _ _ h1 h2, hπ0, ⟨?_, ?_, ?_, ?_⟩, he⟩
  · intro i; apply h.g.injective; rw [he, aut_zero, hD.pole, h.g_zero]
  · intro i j; apply h.g.injective; rw [he, aut_up, hD.ring, h.g_pt]
  · apply h.g.injective
    have := he 0 11
    rw [h.p_zero, aut_pole] at this
    rw [h.g_six, ← hD.anti]; exact this
  · intro c hc hm
    obtain ⟨c, rfl⟩ := π.surjective c
    have hm' : D.Mem c 0 := by
      have := (D.relabel_iso h.g.symm π α h1 h2).mem (b := c) (v := 0)
      rw [show h.g.symm 0 = 0 by rw [Equiv.symm_apply_eq, h.g_zero]] at this
      exact this.1 hm
    refine hD.off c (fun i hi => hc (h.p.symm i) ?_) hm'
    exact (Equiv.eq_symm_apply π).1 (by rw [hπ]; simp [hi])

/-! ### Symmetries by number -/

theorem turn_eq : ∀ (r k : Fin 5) (s : Fin 2), turn r s k = dih r (s == 1) k := by decide +kernel
theorem turnLow_eq : ∀ (r k : Fin 5) (s : Fin 2), turnLow r s k = dihLow r (s == 1) k := by
  decide +kernel

/-- The symmetry with number `w`. -/
def Sym.ofNat (w : ℕ) : Sym where
  r := ![Fin.ofNat 5 w, 0, Fin.ofNat 5 (w / 20), Fin.ofNat 5 (w / 200)]
  s := ![Fin.ofNat 2 (w / 5) == 1, Fin.ofNat 2 (w / 10) == 1, Fin.ofNat 2 (w / 100) == 1,
    Fin.ofNat 2 (w / 1000) == 1]
  sw := Fin.ofNat 2 (w / 2000) == 1
  fix := rfl

theorem turn_ofNat (q s : ℕ) (k : Fin 5) :
    turn (q % 5) (s % 2) k = (dih (Fin.ofNat 5 q) (Fin.ofNat 2 s == 1) k).val :=
  turn_eq (Fin.ofNat 5 q) k (Fin.ofNat 2 s)

theorem turnLow_ofNat (q s : ℕ) (k : Fin 5) :
    turnLow (q % 5) (s % 2) k = (dihLow (Fin.ofNat 5 q) (Fin.ofNat 2 s == 1) k).val :=
  turnLow_eq (Fin.ofNat 5 q) k (Fin.ofNat 2 s)

theorem symN_pt (w : ℕ) (k : Fin 5) :
    symN w (pt 0 k) = 1 + turn (w % 5) (w / 5 % 2) k ∧
    symN w (pt 1 k) = 6 + turn 0 (w / 10 % 2) k ∧
    symN w (pt 2 k) = (bif Nat.beq (w / 2000 % 2) 1 then 16 else 11)
      + turn (w / 20 % 5) (w / 100 % 2) k ∧
    symN w (pt 3 k) = (bif Nat.beq (w / 2000 % 2) 1 then 11 else 16)
      + turn (w / 200 % 5) (w / 1000 % 2) k := by
  fin_cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `symN w` is the permutation of the symmetry with number `w`. -/
theorem symN_eq (w : ℕ) (x : Fin 21) : symN w x = ((Sym.ofNat w).g x).val := by
  obtain ⟨y, rfl⟩ := lab_bijective.2 x
  rw [Sym.g_lab]
  rcases y with _ | ⟨i, k⟩
  · rfl
  · obtain ⟨h0, h1, h2, h3⟩ := symN_pt w k
    have hv : ∀ i j, (pt i j).val = 5 * i.val + 1 + j.val := fun _ _ => rfl
    have hsw : (Sym.ofNat w).sw = (Fin.ofNat 2 (w / 2000) == 1) := rfl
    have hp : ∀ i, (Sym.ofNat w).p i = if (Sym.ofNat w).sw then Equiv.swap 2 3 i else i := by
      intro i; unfold Sym.p; split <;> rfl
    change symN w (pt i k) = (pt ((Sym.ofNat w).p i) (dih ((Sym.ofNat w).r i) ((Sym.ofNat w).s i) k)).val
    rw [hv, hp, hsw]
    have h2000 : Nat.beq (w / 2000 % 2) 1 = (Fin.ofNat 2 (w / 2000) == 1) := by
      rcases Nat.mod_two_eq_zero_or_one (w / 2000) with h | h
      · simp [h, Fin.ofNat]; rfl
      · simp [h, Fin.ofNat]
    fin_cases i
    · refine h0.trans ?_
      rw [turn_ofNat]; cases (Fin.ofNat 2 (w / 2000) == 1) <;> rfl
    · refine h1.trans ?_
      rw [show (0 : ℕ) = 0 % 5 from rfl, turn_ofNat]
      cases (Fin.ofNat 2 (w / 2000) == 1) <;> rfl
    · refine h2.trans ?_
      rw [turn_ofNat, h2000]; cases (Fin.ofNat 2 (w / 2000) == 1) <;> rfl
    · refine h3.trans ?_
      rw [turn_ofNat, h2000]; cases (Fin.ofNat 2 (w / 2000) == 1) <;> rfl

end K21
