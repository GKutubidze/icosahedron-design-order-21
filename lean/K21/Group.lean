import K21.Symmetry

/-!
# The group `H` has order 4000

`H` consists of the permutations of the 21 points that fix `0` and `6` and map the pentagons
`P_0, ..., P_3` to pentagons, `P_0` and `P_1` to themselves. Its elements are exactly the
permutations `Sym.g` used in the witness tables. The main theorem does not need this file.
-/

namespace K21
open Finset

/-- `u` and `v` are consecutive on the pentagon `P_i`. -/
def Pent (i : Fin 4) (u v : Fin 21) : Prop :=
  ∃ k, (u = pt i k ∧ v = pt i (k + 1)) ∨ (v = pt i k ∧ u = pt i (k + 1))

/-- The symmetry group of the normal form. -/
def H : Subgroup (Equiv.Perm (Fin 21)) where
  carrier := {g | g 0 = 0 ∧ g 6 = 6 ∧ ∃ p : Equiv.Perm (Fin 4), p 0 = 0 ∧ p 1 = 1 ∧
    ∀ i u v, Pent (p i) (g u) (g v) ↔ Pent i u v}
  one_mem' := ⟨rfl, rfl, 1, rfl, rfl, fun _ _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro g g' ⟨h1, h2, p, h3, h4, h5⟩ ⟨h1', h2', p', h3', h4', h5'⟩
    exact ⟨by simp [h1, h1'], by simp [h2, h2'], p * p', by simp [h3, h3'], by simp [h4, h4'],
      fun i u v => (h5 _ _ _).trans (h5' _ _ _)⟩
  inv_mem' := by
    rintro g ⟨h1, h2, p, h3, h4, h5⟩
    refine ⟨by rw [Equiv.Perm.inv_eq_iff_eq, h1], by rw [Equiv.Perm.inv_eq_iff_eq, h2], p⁻¹,
      by rw [Equiv.Perm.inv_eq_iff_eq, h3], by rw [Equiv.Perm.inv_eq_iff_eq, h4], fun i u v => ?_⟩
    rw [← h5]; simp

theorem pt_injective : ∀ i j k l, pt i k = pt j l → i = j ∧ k = l := by decide +kernel

theorem dih_succ : ∀ r s k, dih r s (k + 1) = dih r s k + 1 ∨ dih r s k = dih r s (k + 1) + 1 := by
  decide +kernel

theorem dih_surjective (r s) : Function.Surjective (dih r s) :=
  Finite.surjective_of_injective (dih_injective r s)

theorem dih_consecutive : ∀ r s k l, (∃ m, (k = m ∧ l = m + 1) ∨ (l = m ∧ k = m + 1)) ↔
    ∃ m, (dih r s k = m ∧ dih r s l = m + 1) ∨ (dih r s l = m ∧ dih r s k = m + 1) := by
  decide +kernel

theorem pent_pt {i j j' : Fin 4} {k l : Fin 5} : Pent i (pt j k) (pt j' l) ↔
    j = i ∧ j' = i ∧ ∃ m, (k = m ∧ l = m + 1) ∨ (l = m ∧ k = m + 1) := by
  constructor
  · rintro ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨rfl, rfl⟩ := pt_injective _ _ _ _ h1
      obtain ⟨rfl, rfl⟩ := pt_injective _ _ _ _ h2
      exact ⟨rfl, rfl, _, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := pt_injective _ _ _ _ h1
      obtain ⟨rfl, rfl⟩ := pt_injective _ _ _ _ h2
      exact ⟨rfl, rfl, _, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, rfl, m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]

theorem pt_ne_zero : ∀ i k, pt i k ≠ 0 := by decide

theorem not_pent_zero (i : Fin 4) (u : Fin 21) : ¬ Pent i 0 u ∧ ¬ Pent i u 0 := by
  constructor <;> rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  exacts [pt_ne_zero _ _ h1.symm, pt_ne_zero _ _ h2.symm, pt_ne_zero _ _ h2.symm,
    pt_ne_zero _ _ h1.symm]

/-- Every symmetry is in `H`. -/
theorem Sym.g_mem (h : Sym) : h.g ∈ H := by
  refine ⟨h.g_zero, h.g_six, h.p, h.p_zero, h.p_one, fun i u v => ?_⟩
  obtain ⟨x, rfl⟩ := lab_bijective.2 u
  obtain ⟨y, rfl⟩ := lab_bijective.2 v
  rcases x with _ | ⟨j, k⟩
  · rw [show lab none = 0 from rfl, h.g_zero]
    simp [not_pent_zero]
  rcases y with _ | ⟨j', l⟩
  · rw [show lab none = 0 from rfl, h.g_zero]
    simp [not_pent_zero]
  change Pent (h.p i) (h.g (pt j k)) (h.g (pt j' l)) ↔ Pent i (pt j k) (pt j' l)
  rw [h.g_pt, h.g_pt, pent_pt, pent_pt, h.p.injective.eq_iff, h.p.injective.eq_iff]
  constructor
  · rintro ⟨rfl, rfl, h1⟩; exact ⟨rfl, rfl, (dih_consecutive _ _ _ _).2 h1⟩
  · rintro ⟨rfl, rfl, h1⟩; exact ⟨rfl, rfl, (dih_consecutive _ _ _ _).1 h1⟩

/-- `k` and `l` are consecutive positions of a pentagon. -/
def next (k l : Fin 5) : Bool := l == k + 1 || k == l + 1

/-- A map that preserves the 5-cycle is a rotation, possibly with reversal. -/
theorem eq_dih : ∀ a b c d e : Fin 5,
    (next a b && next b c && next c d && next d e && a != c && b != d && c != e) = true →
    (a == dih a (b != a + 1) 0 && b == dih a (b != a + 1) 1 && c == dih a (b != a + 1) 2 &&
      d == dih a (b != a + 1) 3 && e == dih a (b != a + 1) 4) = true := by
  decide +kernel

theorem perm_four : ∀ p : Equiv.Perm (Fin 4), p 0 = 0 → p 1 = 1 →
    p = Equiv.swap 2 3 ∨ p = 1 := by decide +kernel

/-- Every element of `H` is a symmetry. -/
theorem exists_sym {g : Equiv.Perm (Fin 21)} (hg : g ∈ H) : ∃ h : Sym, h.g = g := by
  obtain ⟨h0, h6, p, hp0, hp1, hp⟩ := hg
  -- the image of each pentagon
  have h1 : ∀ i k, ∃ l, g (pt i k) = pt (p i) l := by
    intro i k
    have : Pent (p i) (g (pt i k)) (g (pt i (k + 1))) :=
      (hp _ _ _).2 (pent_pt.2 ⟨rfl, rfl, k, Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨m, ⟨h, -⟩ | ⟨-, h⟩⟩ := this
    exacts [⟨_, h⟩, ⟨_, h⟩]
  choose f hf using h1
  have hfi : ∀ i k l, f i k = f i l → k = l := by
    intro i k l h
    have : g (pt i k) = g (pt i l) := by rw [hf, hf, h]
    exact (pt_injective _ _ _ _ (g.injective this)).2
  have hfs : ∀ i k, f i (k + 1) = f i k + 1 ∨ f i k = f i (k + 1) + 1 := by
    intro i k
    have : Pent (p i) (g (pt i k)) (g (pt i (k + 1))) :=
      (hp _ _ _).2 (pent_pt.2 ⟨rfl, rfl, k, Or.inl ⟨rfl, rfl⟩⟩)
    rw [hf, hf, pent_pt] at this
    obtain ⟨-, -, m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := this
    · left; rw [e1, e2]
    · right; rw [e1, e2]
  have h2 : ∀ i, ∃ r s, ∀ k, f i k = dih r s k := by
    intro i
    have n : ∀ k, next (f i k) (f i (k + 1)) = true := fun k => by
      simpa [next] using hfs i k
    have ne : ∀ k l, k ≠ l → (f i k != f i l) = true := fun k l h => by
      simpa using fun e => h (hfi i _ _ e)
    have h := eq_dih (f i 0) (f i 1) (f i 2) (f i 3) (f i 4) (by
      rw [show next (f i 0) (f i 1) = true from n 0, show next (f i 1) (f i 2) = true from n 1,
        show next (f i 2) (f i 3) = true from n 2, show next (f i 3) (f i 4) = true from n 3,
        ne 0 2 (by decide), ne 1 3 (by decide), ne 2 4 (by decide)]
      rfl)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩ := h
    refine ⟨f i 0, f i 1 != f i 0 + 1, fun k => ?_⟩
    fin_cases k
    exacts [e0, e1, e2, e3, e4]
  choose r s hrs using h2
  have hr1 : r 1 = 0 := by
    have : pt 1 (f 1 0) = pt 1 0 := by
      have := hf 1 0
      rw [hp1] at this
      exact this.symm.trans h6
    have h3 := (pt_injective _ _ _ _ this).2
    rw [hrs] at h3
    revert h3; generalize r 1 = a; generalize s 1 = b; revert a b; decide
  have key : ∀ h : Sym, h.r = r → h.s = s → h.p = p → h.g = g := by
    intro h e1 e2 e3
    ext x
    obtain ⟨y, rfl⟩ := lab_bijective.2 x
    rcases y with _ | ⟨i, k⟩
    · rw [show lab none = 0 from rfl, h.g_zero, h0]
    · change (h.g (pt i k)).val = (g (pt i k)).val
      rw [h.g_pt, hf, hrs, e1, e2, e3]
  rcases perm_four p hp0 hp1 with e | e
  · exact ⟨⟨r, s, true, hr1⟩, key _ rfl rfl (by simp [Sym.p, e])⟩
  · exact ⟨⟨r, s, false, hr1⟩, key _ rfl rfl (by simp [Sym.p, e])⟩

theorem dih_ext : ∀ r r' s s', (∀ k, dih r s k = dih r' s' k) → r = r' ∧ s = s' := by decide +kernel

/-- Different symmetries give different permutations. -/
theorem Sym.g_injective : Function.Injective Sym.g := by
  intro h h' e
  have h1 : ∀ i k, h.p i = h'.p i ∧ dih (h.r i) (h.s i) k = dih (h'.r i) (h'.s i) k := by
    intro i k
    have : h.g (pt i k) = h'.g (pt i k) := by rw [e]
    rw [h.g_pt, h'.g_pt] at this
    exact pt_injective _ _ _ _ this
  have h2 := fun i => dih_ext _ _ _ _ fun k => (h1 i k).2
  have h3 : h.sw = h'.sw := by
    have := (h1 2 0).1
    unfold Sym.p at this
    cases hs : h.sw <;> cases hs' : h'.sw <;> simp [hs, hs'] at this ⊢
  obtain ⟨r, s, sw, hr⟩ := h
  obtain ⟨r', s', sw', hr'⟩ := h'
  obtain rfl : r = r' := funext fun i => (h2 i).1
  obtain rfl : s = s' := funext fun i => (h2 i).2
  obtain rfl : sw = sw' := h3
  rfl

/-- The 4000 choices `(r0, s0, s1, r2, s2, r3, s3, sw)`. -/
def symEquiv : Sym ≃ {r : Fin 4 → Fin 5 // r 1 = 0} × (Fin 4 → Bool) × Bool where
  toFun h := (⟨h.r, h.fix⟩, h.s, h.sw)
  invFun x := ⟨x.1.1, x.2.1, x.2.2, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`|H| = 4000`.** -/
theorem card_H : Nat.card H = 4000 := by
  have e : Sym ≃ H := Equiv.ofBijective (fun h => ⟨h.g, h.g_mem⟩)
    ⟨fun h h' e => Sym.g_injective (congrArg Subtype.val e), fun ⟨g, hg⟩ => by
      obtain ⟨h, rfl⟩ := exists_sym hg
      exact ⟨h, rfl⟩⟩
  have h1 : Fintype.card {r : Fin 4 → Fin 5 // r 1 = 0} = 125 := by decide +kernel
  rw [← Nat.card_congr e, Nat.card_congr symEquiv, Nat.card_eq_fintype_card, Fintype.card_prod, h1]
  simp

/-- The witnesses in the tables are numbers `w < 4000`; each of them stands for an element of `H`. -/
theorem symOfNat_mem (w : ℕ) : (Sym.ofNat w).g ∈ H := (Sym.ofNat w).g_mem

end K21
