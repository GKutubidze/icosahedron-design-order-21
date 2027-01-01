import K21.Symmetry
import K21.TableB0
import K21.TableB1
import Mathlib.Order.PiLex

/-!
# Every flag can be moved to one of the 8,590 subcases

`reduction` combines the normal form (`K21/NormalForm.lean`), the table of blocks B0
(`K21/TableB0.lean`), the table of apex triples (`K21/TableB1.lean`) and the sorting of the blocks
4, 5, 6.
-/

namespace K21
open Finset

/-! ### Digits -/

theorem dig_eq (n i : ℕ) : dig n i = n / 32 ^ i % 32 := by
  have h1 := Nat.and_two_pow_sub_one_eq_mod (n >>> (5 * i)) 5
  have h2 := Nat.shiftRight_eq_div_pow n (5 * i)
  rw [pow_mul] at h2
  change (n >>> (5 * i)) &&& 31 = _
  norm_num at h1 h2
  rw [h1, h2]

theorem dig_ring {a b c d e : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32)
    (he : e < 32) (i : Fin 5) :
    dig (Nat.add a (Nat.mul 32 (Nat.add b (Nat.mul 32 (Nat.add c (Nat.mul 32
      (Nat.add d (Nat.mul 32 e)))))))) i = ![a, b, c, d, e] i := by
  change dig (a + 32 * (b + 32 * (c + 32 * (d + 32 * e)))) i = _
  rw [dig_eq]
  fin_cases i <;> simp <;> omega

theorem rep_lt : ∀ (c : Fin 23) (j : Fin 5), (rep c).getD j 0 < 21 := by decide +kernel
theorem dig_repPack : ∀ (c : Fin 23) (j : Fin 5),
    dig (Nat.mod (Nat.shiftRight repPack (Nat.mul 25 c)) 33554432) j = (rep c).getD j 0 := by
  decide +kernel
theorem dig_pack_rep : ∀ (c : Fin 23) (j : Fin 5), dig (pack (rep c)) j = (rep c).getD j 0 := by
  decide +kernel

theorem moves_spec {w q q' : ℕ} (h : moves w q q' = true) (j : Fin 5) :
    symN w (dig q j) = dig q' (turnLow (w % 5) (w / 5 % 2) j) := by
  simp only [moves, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  fin_cases j
  exacts [Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

/-! ### Moving a flag to `(0, 0)` -/

/-- `D'` arises from `D` by renaming points and blocks so that the flag `(v, b)` becomes `(0, 0)`. -/
def Moves (D D' : Dec) (v : Fin 21) (b : Fin 7) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 21)) (π : Equiv.Perm (Fin 7)), D.Iso D' σ π ∧ σ v = 0 ∧ π b = 0

theorem Moves.trans {D D' D'' : Dec} {v b} (h : Moves D D' v b) (h' : Moves D' D'' 0 0) :
    Moves D D'' v b := by
  obtain ⟨σ, π, h1, h2, h3⟩ := h
  obtain ⟨σ', π', h1', h2', h3'⟩ := h'
  exact ⟨σ.trans σ', π.trans π', fun b u v => (h1' _ _ _).trans (h1 _ _ _), by simp [h2, h2'],
    by simp [h3, h3']⟩

theorem Moves.n_eq {D D' : Dec} {v b} (h : Moves D D' v b) : D'.n 0 0 = D.n b v := by
  obtain ⟨σ, π, h1, h2, h3⟩ := h
  rw [← h1.n_eq b v, h2, h3]

/-- Every class number of `D'` is a class number of `D`. -/
theorem Moves.exists_n {D D' : Dec} {v b} (h : Moves D D' v b) (b' : Fin 7) (v' : Fin 21)
    (hm : D'.Mem b' v') : ∃ b v, D.Mem b v ∧ D'.n b' v' = D.n b v := by
  obtain ⟨σ, π, h1, -, -⟩ := h
  obtain ⟨v', rfl⟩ := σ.surjective v'
  obtain ⟨b', rfl⟩ := π.surjective b'
  exact ⟨b', v', h1.mem.1 hm, h1.n_eq b' v'⟩

/-! ### The known edges of a decomposition in normal form -/

theorem icoAdj_up : ∀ k, icoAdj (up k) (up (k + 1)) = true := by decide +kernel
theorem icoAdj_low : ∀ k, icoAdj (low k) (low (k + 1)) = true := by decide +kernel
theorem icoAdj_low_up : ∀ k, icoAdj (up k) (low k) = true ∧ icoAdj (up (k + 1)) (low k) = true := by
  decide +kernel
theorem icoAdj_pole_low : ∀ k, icoAdj 11 (low k) = true := by decide +kernel

theorem pentMask_spec : ∀ u v : Fin 21, bit2 pentMask u v = true →
    u = v ∨ ∃ i : Fin 4, i ≠ 0 ∧ ∃ k k' : Fin 5, u = pt i k ∧ v = pt i k' ∧
      (k' = k + 1 ∨ k = k' + 1) := by decide +kernel

theorem ring_mem : ∀ x : Fin 21, x ≠ 0 → (∀ k, x ≠ pt 0 k) → x ≠ 6 → x ≠ 7 → x ≠ 10 →
    x.val ∈ ringPts := by decide +kernel

theorem low_ne : ∀ j, low j ≠ 0 ∧ (∀ k, low j ≠ up k) ∧ low j ≠ 11 := by decide
theorem low_injective : Function.Injective low := by decide

section
variable {D : Dec} (hD : NF D)
include hD

theorem NF.adj_pent (i : Fin 4) (k : Fin 5) : D.Adj (bl i) (pt i k) (pt i (k + 1)) := by
  rw [← hD.ring, ← hD.ring]; exact D.adj_pos.2 (icoAdj_up k)

theorem NF.adj_zero (i : Fin 4) (k : Fin 5) : D.Adj (bl i) 0 (pt i k) := by
  rw [← hD.pole i, ← hD.ring]; exact D.adj_pos.2 (icoAdj_zero_up k)

/-- If a marked pair is joined in block `c`, then it lies on the pentagon `P_i` with `c = i ≠ 0`. -/
theorem NF.of_pentMask {c : Fin 7} {u v : Fin 21} (h : D.Adj c u v)
    (hm : bit2 pentMask u v = true) : ∃ i : Fin 4, i ≠ 0 ∧ c = bl i ∧ ∃ k k', u = pt i k ∧ v = pt i k' := by
  rcases pentMask_spec u v hm with e | ⟨i, hi, k, k', rfl, rfl, hk⟩
  · exact absurd e h.ne
  · refine ⟨i, hi, h.block_unique ?_, k, k', rfl, rfl⟩
    rcases hk with rfl | rfl
    exacts [hD.adj_pent i k, (hD.adj_pent i k').symm]

theorem NF.pentMask_zero {u v : Fin 21} (h : D.Adj 0 u v) : bit2 pentMask u v = false := by
  by_contra hm
  obtain ⟨i, hi, hc, -⟩ := hD.of_pentMask h (by simpa using hm)
  exact hi (@bl_injective 0 i hc).symm

/-! ### Block B0 -/

theorem NF.ring_ne (j : Fin 5) : D.e 0 (low j) ≠ 0 ∧ (∀ k, D.e 0 (low j) ≠ pt 0 k) ∧
    D.e 0 (low j) ≠ 6 ∧ D.e 0 (low j) ≠ 7 ∧ D.e 0 (low j) ≠ 10 := by
  have h6 : D.Adj 0 6 (D.e 0 (low j)) := by
    rw [← hD.anti]; exact D.adj_pos.2 (icoAdj_pole_low j)
  have h1 : D.Adj 1 6 7 := hD.adj_pent 1 0
  have h2 : D.Adj 1 10 6 := hD.adj_pent 1 4
  refine ⟨fun h => (low_ne j).1 (D.inj 0 (h.trans (hD.pole 0).symm)),
    fun k h => (low_ne j).2.1 k (D.inj 0 (h.trans (hD.ring 0 k).symm)),
    fun h => (low_ne j).2.2 (D.inj 0 (h.trans hD.anti.symm)), fun h => ?_, fun h => ?_⟩
  · rw [h] at h6; exact absurd (h6.block_unique h1) (by decide)
  · rw [h] at h6; exact absurd (h6.block_unique h2.symm) (by decide)

theorem NF.ring_mem (j : Fin 5) : (D.e 0 (low j)).val ∈ ringPts := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD.ring_ne j
  exact K21.ring_mem _ h1 h2 h3 h4 h5

end

theorem ne_of_ne {u v : ℕ} (h : u ≠ v) : ne u v = true := by
  unfold ne
  cases hb : Nat.beq u v
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem mem_rings {a b c d e : ℕ} (hb : b ∈ ringPts) (hc : c ∈ ringPts) (hd : d ∈ ringPts)
    (he : e ∈ ringPts) (hab : nx a b = true) (hbc : nx b c = true) (hcd : nx c d = true)
    (hde : nx d e = true) (hea : nx e a = true) (hca : c ≠ a) (hda : d ≠ a) (hdb : d ≠ b)
    (heb : e ≠ b) (hec : e ≠ c) : (b, c, d, e) ∈ rings a := by
  simp only [rings, List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true]
  exact ⟨b, ⟨hb, hab⟩, c, ⟨hc, ne_of_ne hca, hbc⟩, d, ⟨hd, ne_of_ne hda, ne_of_ne hdb, hcd⟩,
    e, ⟨he, ne_of_ne heb, ne_of_ne hec, hde, hea⟩, rfl⟩

/-- The block B0 of `D` is the representative of cube `c`. -/
def HasRing (D : Dec) (c : Fin 23) : Prop := ∀ j : Fin 5, (D.e 0 (low j)).val = (rep c).getD j 0

/-- The 35,320 admissible rings: each is the image of a representative under a symmetry. -/
theorem NF.exists_rep {D : Dec} (hD : NF D) : ∃ (c : Fin 23) (h : Sym), ∀ j : Fin 5,
    (h.g ⟨(rep c).getD j 0, rep_lt c j⟩) = D.e 0 (low (dihLow (h.r 0) (h.s 0) j)) := by
  let q : Fin 5 → ℕ := fun j => (D.e 0 (low j)).val
  have hq : ∀ j, q j ∈ ringPts := hD.ring_mem
  have hne : ∀ i j, i ≠ j → q i ≠ q j := fun i j hij h =>
    hij (low_injective (D.inj 0 (Fin.ext h)))
  have hnx : ∀ j, nx (q j) (q (j + 1)) = true := by
    intro j
    have := hD.pentMask_zero (D.adj_pos.2 (icoAdj_low j))
    simp [nx, q, this]
  have hmem : (q 1, q 2, q 3, q 4) ∈ rings (q 0) :=
    mem_rings (hq 1) (hq 2) (hq 3) (hq 4) (hnx 0) (hnx 1) (hnx 2) (hnx 3) (hnx 4)
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide))
  obtain ⟨i, hi, h0⟩ := List.getElem_of_mem (hq 0)
  have htab := tableB0 i hi
  rw [show ringPts.getD i 0 = q 0 by rw [← h0]; simp [List.getD, hi]] at htab
  obtain ⟨n, hn⟩ := (chk_sound htab).2 _ hmem
  simp only [okB0, Bool.and_eq_true] at hn
  obtain ⟨hc, hm⟩ := hn
  have hc : n / 4096 < 23 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hc)
  refine ⟨⟨n / 4096, hc⟩, Sym.ofNat (n % 4096), fun j => Fin.ext ?_⟩
  have hj := moves_spec (w := n % 4096) hm j
  have hr := dig_repPack ⟨n / 4096, hc⟩ j
  rw [← symN_eq]
  refine (congrArg (symN (n % 4096)) hr).symm.trans (hj.trans ?_)
  have hlt : ∀ j, q j < 32 := fun j => lt_trans (D.e 0 (low j)).isLt (by norm_num)
  have ht : turnLow (n % 4096 % 5) (n % 4096 / 5 % 2) j
      = (dihLow ((Sym.ofNat (n % 4096)).r 0) ((Sym.ofNat (n % 4096)).s 0) j).val :=
    turnLow_ofNat _ _ _
  rw [ht, dig_ring (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4)]
  generalize dihLow ((Sym.ofNat (n % 4096)).r 0) ((Sym.ofNat (n % 4096)).s 0) j = k
  fin_cases k <;> rfl

/-- Step 1 of the reduction: B0 becomes one of the 23 representatives. -/
theorem NF.to_rep {D : Dec} (hD : NF D) :
    ∃ D' c, Moves D D' 0 0 ∧ NF D' ∧ HasRing D' c := by
  obtain ⟨c, h, hc⟩ := hD.exists_rep
  obtain ⟨D', π, hi, hπ, hN, he⟩ := hD.act h
  refine ⟨D', c, ⟨_, π, hi, by rw [Equiv.symm_apply_eq, h.g_zero], hπ⟩, hN, fun j => ?_⟩
  have h1 := he 0 (low j)
  rw [h.p_zero, aut_low] at h1
  have h2 := h.g.injective (h1.trans (hc j).symm)
  exact congrArg Fin.val h2

/-! ### Apex triples in B1 -/

/-- In block 1 the pentagon edges `78`, `89`, `9-10` have the apexes `q.1`, `q.2.1`, `q.2.2`. -/
def HasApex (D : Dec) (q : ℕ × ℕ × ℕ) : Prop :=
  (D.e 1 (low 1)).val = q.1 ∧ (D.e 1 (low 2)).val = q.2.1 ∧ (D.e 1 (low 3)).val = q.2.2

/-- The point at each position of B0 in cube `c`. -/
def b0Val (c : Fin 23) : Fin 12 → ℕ :=
  ![0, 1, 2, 3, 4, 5, (rep c).getD 0 0, (rep c).getD 1 0, (rep c).getD 2 0, (rep c).getD 3 0,
    (rep c).getD 4 0, 6]

/-- The edges of the icosahedron in the order of `Enc.b0Edges`. -/
def b0Pos : List (Fin 12 × Fin 12) := (List.finRange 5).flatMap fun i =>
  [(0, up i), (up i, up (i + 1)), (low i, low (i + 1)), (11, low i), (low i, up i),
    (low i, up (i + 1))]

theorem b0Edges_eq : ∀ c : Fin 23,
    Enc.b0Edges (rep c) = b0Pos.map fun p => (b0Val c p.1, b0Val c p.2) := by decide +kernel
theorem icoAdj_iff_b0Pos : ∀ i j, icoAdj i j = true ↔ (i, j) ∈ b0Pos ∨ (j, i) ∈ b0Pos := by
  decide +kernel

theorem NF.b0Val_eq {D : Dec} (hD : NF D) {c : Fin 23} (hc : HasRing D c) (k : Fin 12) :
    (D.e 0 k).val = b0Val c k := by
  have h0 := congrArg Fin.val (hD.pole 0)
  have hr := fun j => congrArg Fin.val (hD.ring 0 j)
  have h6 := congrArg Fin.val hD.anti
  fin_cases k
  exacts [h0, hr 0, hr 1, hr 2, hr 3, hr 4, hc 0, hc 1, hc 2, hc 3, hc 4, h6]

/-- The edges of block 0 are those listed by `Enc.b0Edges`. -/
theorem NF.adj_zero_iff {D : Dec} (hD : NF D) {c : Fin 23} (hc : HasRing D c) (u v : Fin 21) :
    D.Adj 0 u v ↔ (u.val, v.val) ∈ Enc.b0Edges (rep c) ∨ (v.val, u.val) ∈ Enc.b0Edges (rep c) := by
  rw [b0Edges_eq]
  simp only [List.mem_map, Prod.mk.injEq, Prod.exists, ← hD.b0Val_eq hc, Fin.val_inj]
  constructor
  · rintro ⟨i, j, hi, hj, h⟩
    rcases (icoAdj_iff_b0Pos i j).1 h with h | h
    exacts [Or.inl ⟨i, j, h, hi, hj⟩, Or.inr ⟨j, i, h, hj, hi⟩]
  · rintro (⟨i, j, h, hi, hj⟩ | ⟨j, i, h, hj, hi⟩)
    exacts [⟨i, j, hi, hj, (icoAdj_iff_b0Pos i j).2 (Or.inl h)⟩,
      ⟨i, j, hi, hj, (icoAdj_iff_b0Pos i j).2 (Or.inr h)⟩]

theorem badMask_spec : ∀ (c : Fin 23) (u v : Fin 21), bit2 (badMask (rep c)) u v = true →
    bit2 pentMask u v = true ∨ (u.val, v.val) ∈ Enc.b0Edges (rep c) ∨
      (v.val, u.val) ∈ Enc.b0Edges (rep c) := by decide +kernel

theorem apex_mem : ∀ x : Fin 21, x ≠ 0 → (∀ k, x ≠ pt 1 k) → x.val ∈ apexPts := by decide +kernel

theorem NF.apex_ne {D : Dec} (hD : NF D) (j : Fin 5) :
    D.e 1 (low j) ≠ 0 ∧ ∀ k, D.e 1 (low j) ≠ pt 1 k :=
  ⟨fun h => (low_ne j).1 (D.inj 1 (h.trans (hD.pole 1).symm)),
    fun k h => (low_ne j).2.1 k (D.inj 1 (h.trans (hD.ring 1 k).symm))⟩

/-- Edges of block 1 that end in a lower vertex are not marked in `badMask`. -/
theorem NF.free {D : Dec} (hD : NF D) {c : Fin 23} (hc : HasRing D c) {u : Fin 21} {j : Fin 5}
    (h : D.Adj 1 u (D.e 1 (low j))) : bit2 (badMask (rep c)) u (D.e 1 (low j)).val = false := by
  by_contra hm
  rcases badMask_spec c _ _ (by simpa using hm) with hp | hb
  · obtain ⟨i, -, h1, k, k', -, h2⟩ := hD.of_pentMask h hp
    obtain rfl := @bl_injective 1 i h1
    exact (hD.apex_ne j).2 k' h2
  · exact absurd (h.block_unique ((hD.adj_zero_iff hc _ _).2 hb)) (by decide)

theorem mem_apexes {M a b d : ℕ} (ha : a ∈ apexPts) (hb : b ∈ apexPts) (hd : d ∈ apexPts)
    (h7a : bit2 M 7 a = false) (h8a : bit2 M 8 a = false) (h8b : bit2 M 8 b = false)
    (h9b : bit2 M 9 b = false) (hba : bit2 M b a = false) (h9d : bit2 M 9 d = false)
    (h10d : bit2 M 10 d = false) (hdb : bit2 M d b = false) (nba : b ≠ a) (nda : d ≠ a)
    (ndb : d ≠ b) : (a, b, d) ∈ apexes M := by
  simp only [apexes, List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true']
  exact ⟨a, ⟨ha, h7a, h8a⟩, b, ⟨hb, ne_of_ne nba, h8b, h9b, hba⟩, d,
    ⟨hd, ne_of_ne nda, ne_of_ne ndb, h9d, h10d, hdb⟩, rfl⟩

theorem subcases_lt : ∀ c, ∀ q ∈ subcases c, q.1 < 21 ∧ q.2.1 < 21 ∧ q.2.2 < 21 := by
  decide +kernel

/-- What the test `okB1` says about the symmetry number `w`. -/
theorem okB1_spec {w P a b d : ℕ} {E : ℕ × ℕ × ℕ} (hm : moves w P P = true)
    (h : cond (Nat.beq (Nat.mod (Nat.div w 10) 2) 1)
        (match E with
          | (a', b', d') => Nat.beq (symN w a') d && (Nat.beq (symN w b') b && Nat.beq (symN w d') a))
        (match E with
          | (a', b', d') => Nat.beq (symN w a') a && (Nat.beq (symN w b') b && Nat.beq (symN w d') d))
      = true) :
    ∃ h : Sym, (∀ j : Fin 5, ∀ hx : dig P j < 21, (h.g ⟨dig P j, hx⟩).val
        = dig P (dihLow (h.r 0) (h.s 0) j)) ∧
      (∀ hx : E.1 < 21, (h.g ⟨E.1, hx⟩).val = if h.s 1 then d else a) ∧
      (∀ hx : E.2.1 < 21, (h.g ⟨E.2.1, hx⟩).val = b) ∧
      (∀ hx : E.2.2 < 21, (h.g ⟨E.2.2, hx⟩).val = if h.s 1 then a else d) := by
  refine ⟨Sym.ofNat w, fun j hx => ?_, ?_⟩
  · rw [← symN_eq]
    exact (moves_spec hm j).trans (congrArg (dig P) (turnLow_ofNat _ _ _))
  · obtain ⟨a', b', d'⟩ := E
    have hs : (Sym.ofNat w).s 1 = (Fin.ofNat 2 (w / 10) == 1) := rfl
    have hb : Nat.beq (Nat.mod (Nat.div w 10) 2) 1 = (Fin.ofNat 2 (w / 10) == 1) := by
      change Nat.beq (w / 10 % 2) 1 = _
      rcases Nat.mod_two_eq_zero_or_one (w / 10) with h | h
      · simp [h, Fin.ofNat]; rfl
      · simp [h, Fin.ofNat]
    rw [hb] at h
    simp only [← symN_eq, hs]
    cases hc : (Fin.ofNat 2 (w / 10) == 1)
    all_goals
      simp only [hc, Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at h
      exact ⟨fun _ => Nat.eq_of_beq_eq_true h.1, fun _ => Nat.eq_of_beq_eq_true h.2.1,
        fun _ => Nat.eq_of_beq_eq_true h.2.2⟩

/-- Step 2 of the reduction: by a symmetry that fixes B0, the apex triple becomes one of the listed
ones. -/
theorem NF.to_subcase {D : Dec} (hD : NF D) {c : Fin 23} (hc : HasRing D c) :
    ∃ D' q, Moves D D' 0 0 ∧ NF D' ∧ HasRing D' c ∧ q ∈ subcases c ∧ HasApex D' q := by
  let q : Fin 5 → ℕ := fun j => (D.e 1 (low j)).val
  have hq : ∀ j, q j ∈ apexPts := fun j => apex_mem _ (hD.apex_ne j).1 (hD.apex_ne j).2
  have hne : ∀ i j, i ≠ j → q i ≠ q j := fun i j hij h =>
    hij (low_injective (D.inj 1 (Fin.ext h)))
  have hup : ∀ k j, icoAdj (up k) (low j) = true → bit2 (badMask (rep c)) (pt 1 k) (q j) = false := by
    intro k j h
    have h' : D.Adj 1 (D.e 1 (up k)) (D.e 1 (low j)) := D.adj_pos.2 h
    rw [show D.e 1 (up k) = pt 1 k from hD.ring 1 k] at h'
    exact hD.free hc h'
  have hlow : ∀ i j, icoAdj (low i) (low j) = true → bit2 (badMask (rep c)) (q i) (q j) = false :=
    fun i j h => hD.free hc (D.adj_pos.2 h)
  have hmem : (q 1, q 2, q 3) ∈ apexes (badMask (rep c)) :=
    mem_apexes (hq 1) (hq 2) (hq 3) (hup 1 1 (by decide +kernel)) (hup 2 1 (by decide +kernel))
      (hup 2 2 (by decide +kernel)) (hup 3 2 (by decide +kernel)) (hlow 2 1 (by decide +kernel))
      (hup 3 3 (by decide +kernel)) (hup 4 3 (by decide +kernel)) (hlow 3 2 (by decide +kernel))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  obtain ⟨n, hn⟩ := (chk_sound (tableB1 c)).2 _ hmem
  simp only [okB1, Bool.and_eq_true] at hn
  obtain ⟨hlen, hm, hap⟩ := hn
  have hlen : n / 4096 < (subcases c).length := Nat.le_of_ble_eq_true hlen
  have hent : entry (subPack.getD c.val 0) (Nat.div n 4096) ∈ subcases c := by
    have := List.mem_map_of_mem (f := entry (subPack.getD c.val 0)) (List.mem_range.2 hlen)
    rwa [entry_subPack] at this
  obtain ⟨h, hfix, hap⟩ := okB1_spec (w := n % 4096) hm hap
  obtain ⟨D', π, hi, hπ, hN, he⟩ := hD.act h
  refine ⟨D', _, ⟨_, π, hi, by rw [Equiv.symm_apply_eq, h.g_zero], hπ⟩, hN, fun j => ?_, hent, ?_⟩
  · -- B0 is fixed
    have h1 := he 0 (low j)
    rw [h.p_zero, aut_low] at h1
    have hx : dig (pack (rep c)) j < 21 := by rw [dig_pack_rep]; exact rep_lt c j
    have h2 := hfix j hx
    rw [dig_pack_rep c (dihLow _ _ j), ← hc] at h2
    have h3 := congrArg Fin.val (h.g.injective (h1.trans (Fin.ext h2).symm))
    exact h3.trans (dig_pack_rep c j)
  · -- the apexes
    obtain ⟨l1, l2, l3⟩ := subcases_lt c _ hent
    have h1 : ∀ j, h.g (D'.e 1 (low j)) = D.e 1 (low (dihLow 0 (h.s 1) j)) := by
      intro j
      have := he 1 (low j)
      rwa [h.p_one, aut_low, h.fix] at this
    have key : ∀ (j : Fin 5) (x : ℕ) (hx : x < 21),
        (h.g ⟨x, hx⟩).val = q (dihLow 0 (h.s 1) j) → (D'.e 1 (low j)).val = x := by
      intro j x hx e
      exact congrArg Fin.val (h.g.injective ((h1 j).trans (Fin.ext e).symm))
    obtain ⟨a1, a2, a3⟩ := hap
    refine ⟨key 1 _ l1 ?_, key 2 _ l2 ?_, key 3 _ l3 ?_⟩
    · refine (a1 l1).trans ?_; cases h.s 1 <;> rfl
    · refine (a2 l2).trans ?_; cases h.s 1 <;> rfl
    · refine (a3 l3).trans ?_; cases h.s 1 <;> rfl

/-! ### The class number in normal form -/

theorem cls_eq : ∀ c : Fin 23,
    (univ.filter fun q : Fin 21 => (q = 8 ∨ q = 9) ∧ q.val ∈ rep c).card = cls c := by decide +kernel

theorem rep_getD_mem : ∀ (c : Fin 23) (j : Fin 5), (rep c).getD j 0 ∈ rep c := by decide +kernel
theorem exists_rep_getD : ∀ (c : Fin 23), ∀ x ∈ rep c, ∃ j : Fin 5, (rep c).getD j 0 = x := by
  decide +kernel
theorem icoAdj_pole : ∀ k, icoAdj 11 k = true → ∃ j, k = low j := by decide +kernel
theorem icoAdj_zero : ∀ k, icoAdj 0 k = true → ∃ j, k = up j := by decide +kernel
theorem pt_one : ∀ j, pt 1 j ≠ 6 → pt 1 j ≠ 7 → pt 1 j ≠ 10 → pt 1 j = 8 ∨ pt 1 j = 9 := by decide

/-- `n(0, B0)` is the number of points of the lower ring among `8`, `9`. -/
theorem NF.n_eq {D : Dec} (hD : NF D) {c : Fin 23} (hc : HasRing D c) : D.n 0 0 = cls c := by
  classical
  have hanti : D.Anti 0 0 6 := by
    have := (D.anti_pos (b := 0) (i := 0) (j := 11)).2 rfl
    rwa [show D.e 0 0 = 0 from hD.pole 0, hD.anti] at this
  have h16 : D.Adj 1 0 6 := hD.adj_zero 1 0
  rw [← cls_eq, Dec.n]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨z, c', hz, hzq, hvz, hvq⟩
    obtain rfl := (D.existsUnique_anti hanti.1).unique hz hanti
    obtain rfl := hvz.block_unique h16
    obtain ⟨k, rfl⟩ := hzq.mem_right
    have hk : icoAdj 11 k = true := by
      rw [← hD.anti] at hzq; exact D.adj_pos.1 hzq
    obtain ⟨j, rfl⟩ := icoAdj_pole k hk
    obtain ⟨k', hk'⟩ := hvq.mem_right
    have hk'' : icoAdj 0 k' = true := by
      rw [← hk', ← show D.e 1 0 = 0 from hD.pole 1] at hvq; exact D.adj_pos.1 hvq
    obtain ⟨j', rfl⟩ := icoAdj_zero k' hk''
    obtain ⟨-, -, h6, h7, h10⟩ := hD.ring_ne j
    have hpt : pt 1 j' = D.e 0 (low j) := (hD.ring 1 j').symm.trans hk'
    refine ⟨?_, by rw [hc]; exact rep_getD_mem c j⟩
    rw [← hpt] at h6 h7 h10 ⊢
    exact pt_one j' h6 h7 h10
  · rintro ⟨h89, hmem⟩
    obtain ⟨j, hj⟩ := exists_rep_getD c _ hmem
    have hq : D.e 0 (low j) = q := Fin.ext ((hc j).trans hj)
    refine ⟨6, 1, hanti, ?_, h16, ?_⟩
    · rw [← hq, ← hD.anti]; exact D.adj_pos.2 (icoAdj_pole_low j)
    · rcases h89 with rfl | rfl
      exacts [hD.adj_zero 1 2, hD.adj_zero 1 3]

/-! ### Sorting the blocks 4, 5, 6 -/

/-- The points of block `b`, as a row of bits. -/
def row (D : Dec) (b : Fin 7) : Lex (Fin 21 → Bool) := toLex fun v => decide (D.Mem b v)

/-- The rows of blocks 4, 5, 6 are in decreasing lexicographic order; equal rows are allowed. -/
def Sorted (D : Dec) : Prop := row D 5 ≤ row D 4 ∧ row D 6 ≤ row D 5

theorem exists_sort {α : Type*} [LinearOrder α] (f : Fin 7 → α) : ∃ π : Equiv.Perm (Fin 7),
    (∀ i, π (bl i) = bl i) ∧ f (π 5) ≤ f (π 4) ∧ f (π 6) ≤ f (π 5) := by
  rcases le_total (f 4) (f 5) with h1 | h1 <;> rcases le_total (f 5) (f 6) with h2 | h2 <;>
    rcases le_total (f 4) (f 6) with h3 | h3
  · exact ⟨Equiv.swap 4 6, by decide, h2, h1⟩
  · exact ⟨Equiv.swap 4 6, by decide, h2, h1⟩
  · exact ⟨Equiv.swap 4 6 * Equiv.swap 4 5, by decide, h2, h3⟩
  · exact ⟨Equiv.swap 4 5, by decide, h1, h3⟩
  · exact ⟨Equiv.swap 4 5 * Equiv.swap 4 6, by decide, h3, h1⟩
  · exact ⟨Equiv.swap 5 6, by decide, h3, h2⟩
  · exact ⟨1, by decide, h1, h2⟩
  · exact ⟨1, by decide, h1, h2⟩

/-- Step 3 of the reduction: sorting the blocks 4, 5, 6 changes nothing else. -/
theorem NF.to_sorted {D : Dec} (hD : NF D) :
    ∃ D', Moves D D' 0 0 ∧ NF D' ∧ (∀ i, D'.e (bl i) = D.e (bl i)) ∧ Sorted D' := by
  obtain ⟨π, hπ, h1, h2⟩ := exists_sort (row D)
  let D' := D.relabel 1 π.symm (fun _ => id) (fun _ _ _ => rfl) (fun _ => Function.injective_id)
  have he : ∀ c, D'.e c = D.e (π c) := fun c => rfl
  have hr : ∀ c, row D' c = row D (π c) := fun c => rfl
  have hb : ∀ i, D'.e (bl i) = D.e (bl i) := fun i => by rw [he, hπ]
  refine ⟨D', ⟨1, π.symm, D.relabel_iso _ _ _ _ _, rfl, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hb, ?_⟩
  · rw [Equiv.symm_apply_eq]; exact (hπ 0).symm
  · intro i; rw [hb]; exact hD.pole i
  · intro i j; rw [hb]; exact hD.ring i j
  · rw [show D'.e 0 = D.e 0 from hb 0]; exact hD.anti
  · intro b hbl hm
    refine hD.off (π b) (fun i hi => hbl i ?_) hm
    exact π.injective (hi.trans (hπ i).symm)
  · exact ⟨by rw [hr, hr]; exact h1, by rw [hr, hr]; exact h2⟩

/-- **The reduction.** Every flag `(v, b)` of every decomposition can be moved to `(0, 0)` in such a
way that the result is in normal form, its block 0 is one of the 23 representatives, its apex triple
is one of the listed subcases, and blocks 4, 5, 6 are sorted. -/
theorem reduction (D : Dec) (b : Fin 7) (v : Fin 21) (hv : D.Mem b v) :
    ∃ D' c q, Moves D D' v b ∧ NF D' ∧ HasRing D' c ∧ q ∈ subcases c ∧ HasApex D' q ∧
      Sorted D' := by
  obtain ⟨D1, σ, π, h1, hσ, hπ, N1⟩ := exists_normal_form D b v hv
  obtain ⟨D2, c, m2, N2, r2⟩ := N1.to_rep
  obtain ⟨D3, q, m3, N3, r3, hq, a3⟩ := N2.to_subcase r2
  obtain ⟨D4, m4, N4, e4, s4⟩ := N3.to_sorted
  refine ⟨D4, c, q, ((Moves.trans ⟨σ, π, h1, hσ, hπ⟩ m2).trans m3).trans m4, N4, ?_, hq, ?_, s4⟩
  · intro j; rw [show D4.e 0 = D3.e 0 from e4 0]; exact r3 j
  · unfold HasApex; rw [show D4.e 1 = D3.e 1 from e4 1]; exact a3

end K21
