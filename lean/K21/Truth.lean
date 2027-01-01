import K21.Reduction

/-!
# The meaning of the variables

`truth D` is the assignment given by a decomposition `D`. The lemmas `is_x`, `is_m`, ... say what the
variables of `K21/Encoder.lean` mean under it; they include that the numbering is unambiguous.
-/

namespace K21
open Finset Enc

/-! ### Lists -/

theorem rel_of_mem_pairs {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (hp : (a, b) ∈ pairs l) : R a b ∧ a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [pairs] at hp
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at hp
    rcases hp with ⟨d, hd, rfl, rfl⟩ | hp
    · exact ⟨h.1 d hd, by simp, by simp [hd]⟩
    · obtain ⟨h1, h2, h3⟩ := ih h.2 hp
      exact ⟨h1, by simp [h2], by simp [h3]⟩

theorem rel_of_mem_triples {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b c : α}
    (hp : (a, b, c) ∈ triples l) : R a b ∧ R a c ∧ R b c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l := by
  induction l with
  | nil => simp [triples] at hp
  | cons d l ih =>
    rw [List.pairwise_cons] at h
    simp only [triples, List.mem_append, List.mem_map, Prod.mk.injEq] at hp
    rcases hp with ⟨p, hp, rfl, rfl, rfl⟩ | hp
    · obtain ⟨h1, h2, h3⟩ := rel_of_mem_pairs h.2 hp
      exact ⟨h.1 _ h2, h.1 _ h3, h1, by simp, by simp [h2], by simp [h3]⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih h.2 hp
      exact ⟨h1, h2, h3, by simp [h4], by simp [h5], by simp [h6]⟩

theorem sublist_of_mem_combos {α : Type} {k : ℕ} {l S : List α} (h : S ∈ combos k l) :
    S.Sublist l ∧ S.length = k := by
  induction l generalizing k S with
  | nil => cases k <;> simp_all [combos]
  | cons a l ih =>
    cases k with
    | zero => simp_all [combos]
    | succ k =>
      simp only [combos, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · exact ⟨(ih hc).1.cons_cons a, by simp [(ih hc).2]⟩
      · exact ⟨(ih h).1.cons a, (ih h).2⟩

theorem mem_pairs_of_lt {α : Type} [Preorder α] {l : List α} (h : l.Pairwise (· < ·)) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : (a, b) ∈ pairs l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd hab (lt_irrefl _)
      · exact Or.inl ⟨b, hb', rfl, rfl⟩
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd (hab.trans (h.1 a ha')) (lt_irrefl _)
      · exact Or.inr (ih h.2 ha' hb')

theorem mem_triples_of_lt {α : Type} [Preorder α] {l : List α} (h : l.Pairwise (· < ·)) {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a < b) (hbc : b < c) : (a, b, c) ∈ triples l := by
  induction l with
  | nil => simp at ha
  | cons d l ih =>
    have h' := h
    rw [List.pairwise_cons] at h
    simp only [triples, List.mem_append, List.mem_map, Prod.mk.injEq]
    have tail : ∀ x ∈ d :: l, d < x → x ∈ l := by
      intro x hx hdx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [absurd hdx (lt_irrefl _), hx]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Or.inl ⟨(b, c), mem_pairs_of_lt h.2 (tail b hb hab) (tail c hc (hab.trans hbc)) hbc,
        rfl, rfl⟩
    · have hda := h.1 a ha
      exact Or.inr (ih h.2 ha (tail b hb (hda.trans hab)) (tail c hc (hda.trans (hab.trans hbc))))

/-- If `f` numbers the entries of `L` in order, then `f x` is the position of `x`. -/
theorem getElem?_of_range {α : Type} {L : List α} {f : α → ℕ} {n : ℕ} (h : L.map f = List.range n)
    {x : α} (hx : x ∈ L) : L[f x]? = some x ∧ f x < n := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hlen : L.length = n := by simpa using congrArg List.length h
  have h1 : (L.map f)[i]'(by simpa using hi) = (List.range n)[i]'(by simpa [← hlen] using hi) := by
    simp only [h]
  have h2 : f L[i] = i := by simpa using h1
  rw [h2]
  exact ⟨List.getElem?_eq_getElem hi, hlen ▸ hi⟩

theorem V_sorted : V.Pairwise (· < ·) := by decide +kernel
theorem B_sorted : B.Pairwise (· < ·) := by decide +kernel
theorem mem_V (v : Fin 21) : v ∈ V := List.mem_finRange v
theorem mem_B (b : Fin 7) : b ∈ B := List.mem_finRange b

/-! ### The numbering -/

/-- The pairs `(i, j)` for which a counter has an output, in order. -/
def cpairs (cap n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range (min (i + 1) cap)).map fun j => (i + 1, j + 1)

theorem mem_cpairs {cap n i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ n) (hj : 1 ≤ j) (hj' : j ≤ min i cap) :
    (i, j) ∈ cpairs cap n := by
  simp only [cpairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨i - 1, by omega, j - 1, by rw [Nat.sub_add_cancel hi]; omega, by omega, by omega⟩

theorem eix_range : (pairs V).map (fun p => eix p.1 p.2) = List.range 210 := by decide +kernel
theorem tix_range : (triples V).map (fun p => tix p.1 p.2.1 p.2.2) = List.range 1330 := by
  decide +kernel
theorem cix6_range : (cpairs 6 20).map (fun p => cix 6 p.1 p.2) = List.range 105 := by decide +kernel
theorem cix13_range : (cpairs 13 21).map (fun p => cix 13 p.1 p.2) = List.range 195 := by
  decide +kernel
theorem six_range : ∀ v : Fin 21,
    (pairs (V.filter (· ≠ v))).map (fun p => six v p.1 p.2) = List.range 190 := by decide +kernel

theorem eix_comm (u v : ℕ) : eix u v = eix v u := by
  unfold eix; rw [min_comm, max_comm]
theorem six_comm (v z q : ℕ) : six v z q = six v q z := by
  unfold six; rw [min_comm, max_comm]
theorem tix_comm₁ (u v w : ℕ) : tix u v w = tix v u w := by
  unfold tix
  rw [min_left_comm, max_left_comm, show u + v + w = v + u + w by omega]
theorem tix_comm₂ (u v w : ℕ) : tix u v w = tix u w v := by
  unfold tix
  rw [min_comm v w, max_comm v w, show u + v + w = u + w + v by omega]

theorem eix_spec {u v : Fin 21} (h : u < v) : (pairs V)[eix u v]? = some (u, v) ∧ eix u v < 210 :=
  getElem?_of_range eix_range (mem_pairs_of_lt V_sorted (mem_V u) (mem_V v) h)
theorem tix_spec {u v w : Fin 21} (h : u < v) (h' : v < w) :
    (triples V)[tix u v w]? = some (u, v, w) ∧ tix u v w < 1330 := by
  have := getElem?_of_range tix_range
    (mem_triples_of_lt V_sorted (mem_V u) (mem_V v) (mem_V w) h h')
  exact this
theorem six_spec {v z q : Fin 21} (hz : z ≠ v) (hq : q ≠ v) (h : z < q) :
    (pairs (V.filter (· ≠ v)))[six v z q]? = some (z, q) ∧ six v z q < 190 :=
  getElem?_of_range (six_range v) (mem_pairs_of_lt (V_sorted.filter _)
    (List.mem_filter.2 ⟨mem_V z, by simpa using hz⟩) (List.mem_filter.2 ⟨mem_V q, by simpa using hq⟩) h)

/-! ### The assignment -/

namespace Dec
variable (D : Dec)

/-- The triangle `uvw` has its three edges in one block. -/
def Tri (u v w : Fin 21) : Prop := ∃ b, D.Adj b u v ∧ D.Adj b u w ∧ D.Adj b v w
/-- The edges `vz` and `vq` lie in one block. -/
def Same (v z q : Fin 21) : Prop := ∃ b, D.Adj b v z ∧ D.Adj b v q
/-- How many of the first `i` other points are joined to `v` in block `b`. -/
def cntE (v : Fin 21) (b : Fin 7) (i : ℕ) : ℕ :=
  ((V.filter (· ≠ v)).take i).countP fun w => decide (D.Adj b v w)
/-- How many of the first `i` points lie in block `b`. -/
def cntM (b : Fin 7) (i : ℕ) : ℕ := (V.take i).countP fun v => decide (D.Mem b v)
/-- Blocks `b` and `b + 1` contain the same points among `1..v`. -/
def Agree (b v : ℕ) : Prop := ∀ i : Fin 21, 1 ≤ i.val → i.val ≤ v →
  (D.Mem (Fin.ofNat 7 b) i ↔ D.Mem (Fin.ofNat 7 (b + 1)) i)

theorem Tri.comm₁ {D : Dec} {u v w} : D.Tri u v w ↔ D.Tri v u w :=
  ⟨fun ⟨b, h1, h2, h3⟩ => ⟨b, h1.symm, h3, h2⟩, fun ⟨b, h1, h2, h3⟩ => ⟨b, h1.symm, h3, h2⟩⟩
theorem Tri.comm₂ {D : Dec} {u v w} : D.Tri u v w ↔ D.Tri u w v :=
  ⟨fun ⟨b, h1, h2, h3⟩ => ⟨b, h2, h1, h3.symm⟩, fun ⟨b, h1, h2, h3⟩ => ⟨b, h2, h1, h3.symm⟩⟩
theorem Same.comm {D : Dec} {v z q} : D.Same v z q ↔ D.Same v q z :=
  ⟨fun ⟨b, h1, h2⟩ => ⟨b, h2, h1⟩, fun ⟨b, h1, h2⟩ => ⟨b, h2, h1⟩⟩
theorem Anti.symm {D : Dec} {b u v} (h : D.Anti b u v) : D.Anti b v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun e => h.2.2.2.1 e.symm, fun w hw => h.2.2.2.2 w ⟨hw.2.symm, hw.1.symm⟩⟩

/-- The truth value of variable number `k` in the assignment given by `D`. -/
def truth (k : ℕ) : Prop :=
  if k < 1471 then ∃ u v, ∃ b : Fin 7, (pairs V)[(k - 1) / 7]? = some (u, v) ∧ b.val = (k - 1) % 7 ∧
    D.Adj b u v
  else if k < 1681 then False
  else if k < 1828 then ∃ (v : Fin 21) (b : Fin 7), 1681 + (7 * v.val + b.val) = k ∧ D.Mem b v
  else if k < 3158 then ∃ u v w, (triples V)[k - 1828]? = some (u, v, w) ∧ D.Tri u v w
  else if k < 18593 then ∃ (v : Fin 21) (b : Fin 7) (i j : ℕ), 7 * v.val + b.val = (k - 3158) / 105 ∧
    (cpairs 6 20)[(k - 3158) % 105]? = some (i, j) ∧ j ≤ D.cntE v b i
  else if k < 19958 then ∃ (b : Fin 7) (i j : ℕ), b.val = (k - 18593) / 195 ∧
    (cpairs 13 21)[(k - 18593) % 195]? = some (i, j) ∧ j ≤ D.cntM b i
  else if k < 21428 then ∃ u v, ∃ b : Fin 7, (pairs V)[(k - 19958) / 7]? = some (u, v) ∧
    b.val = (k - 19958) % 7 ∧ D.Anti b u v
  else if k < 21468 then ∃ b v, 4 ≤ b ∧ 1 ≤ v ∧ v ≤ 20 ∧ 21428 + 20 * (b - 4) + (v - 1) = k ∧
    D.Agree b v
  else if k < 25458 then ∃ v z q : Fin 21, v.val = (k - 21468) / 190 ∧
    (pairs (V.filter (· ≠ v)))[(k - 21468) % 190]? = some (z, q) ∧ D.Same v z q
  else ∃ (v z q : Fin 21) (b : Fin 7), z ≠ v ∧ q ≠ v ∧ q ≠ z ∧
    25458 + 19 * (7 * (20 * v.val + skip v z) + b.val) + skip2 v z q = k ∧
    D.Anti b v z ∧ D.Adj b z q ∧ D.Same v z q

end Dec

/-- The literal `l` means `P`, and its negation means `¬ P`. -/
def Is (τ : ℕ → Prop) (l : ℤ) (P : Prop) : Prop := (Holds τ l ↔ P) ∧ (Holds τ (-l) ↔ ¬ P)

theorem is_cast {τ : ℕ → Prop} {n : ℕ} {P : Prop} (hn : 0 < n) (h : τ n ↔ P) :
    Is τ ((n : ℕ) : ℤ) P := by
  constructor
  · rw [← h]; simp [Holds, hn]
  · rw [← h]; simp [Holds, hn]

variable {D : Dec}

theorem is_x {u v : Fin 21} (h : u ≠ v) (b : Fin 7) : Is D.truth (x u v b) (D.Adj b u v) := by
  wlog huv : u < v generalizing u v
  · have := this h.symm (lt_of_le_of_ne (not_lt.1 huv) h.symm)
    unfold x at this ⊢
    rw [eix_comm, show D.Adj b u v ↔ D.Adj b v u from ⟨fun h => h.symm, fun h => h.symm⟩]
    exact this
  obtain ⟨h1, h2⟩ := eix_spec huv
  have hb := b.isLt
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_left (by omega), show (1 + 7 * eix u v + b.val - 1) / 7 = eix u v by omega,
    show (1 + 7 * eix u v + b.val - 1) % 7 = b.val by omega, h1]
  constructor
  · rintro ⟨u', v', b', e, hb', ha⟩
    obtain rfl := Fin.ext hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ha
  · exact fun ha => ⟨u, v, b, rfl, rfl, ha⟩

theorem is_y {u v : Fin 21} (h : u ≠ v) : Is D.truth (y u v) False := by
  have h2 : eix u v < 210 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (eix_spec h).2
    · rw [eix_comm]; exact (eix_spec h).2
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem is_m (v : Fin 21) (b : Fin 7) : Is D.truth (m v b) (D.Mem b v) := by
  have hv := v.isLt
  have hb := b.isLt
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  constructor
  · rintro ⟨v', b', e, h⟩
    have hv' := v'.isLt
    have hb' := b'.isLt
    obtain rfl : v' = v := Fin.ext (by omega)
    obtain rfl : b' = b := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨v, b, rfl, h⟩

theorem is_t {u v w : Fin 21} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Is D.truth (t u v w) (D.Tri u v w) := by
  -- first for increasing triples
  have sorted : ∀ {u v w : Fin 21}, u < v → v < w → Is D.truth (t u v w) (D.Tri u v w) := by
    intro u v w h h'
    obtain ⟨h1, h2⟩ := tix_spec h h'
    refine is_cast (by omega) ?_
    unfold Dec.truth
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 1828 + tix u v w - 1828 = tix u v w by omega, h1]
    constructor
    · rintro ⟨u', v', w', e, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact h
    · exact fun h => ⟨u, v, w, rfl, h⟩
  have swap₁ : ∀ {u v w : Fin 21}, Is D.truth (t u v w) (D.Tri u v w) →
      Is D.truth (t v u w) (D.Tri v u w) := by
    intro u v w h
    unfold t at h ⊢
    rwa [tix_comm₁, Dec.Tri.comm₁]
  have swap₂ : ∀ {u v w : Fin 21}, Is D.truth (t u v w) (D.Tri u v w) →
      Is D.truth (t u w v) (D.Tri u w v) := by
    intro u v w h
    unfold t at h ⊢
    rwa [tix_comm₂, Dec.Tri.comm₂]
  rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huw with h2 | h2 <;>
    rcases lt_or_gt_of_ne hvw with h3 | h3
  · exact sorted h1 h3
  · exact swap₂ (sorted h2 h3)
  · exact absurd (h1.trans h3) (lt_asymm h2)
  · exact swap₂ (swap₁ (sorted h2 h1))
  · exact swap₁ (sorted h1 h2)
  · exact absurd (h3.trans h1) (lt_asymm h2)
  · exact swap₁ (swap₂ (sorted h3 h2))
  · exact swap₁ (swap₂ (swap₁ (sorted h3 h1)))

theorem is_s2 (v : Fin 21) (b : Fin 7) {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 20) (hj : 1 ≤ j)
    (hj' : j ≤ min i 6) : Is D.truth (s2 v b i j) (j ≤ D.cntE v b i) := by
  obtain ⟨h1, h2⟩ := getElem?_of_range cix6_range (mem_cpairs hi hi' hj hj')
  have hv := v.isLt
  have hb := b.isLt
  simp only at h1 h2
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (3158 + 105 * (7 * v.val + b.val) + cix 6 i j - 3158) / 105 = 7 * v.val + b.val by omega,
    show (3158 + 105 * (7 * v.val + b.val) + cix 6 i j - 3158) % 105 = cix 6 i j by omega, h1]
  constructor
  · rintro ⟨v', b', i', j', e, e', h⟩
    have hb' := b'.isLt
    obtain rfl : v' = v := Fin.ext (by omega)
    obtain rfl : b' = b := Fin.ext (by omega)
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact h
  · exact fun h => ⟨v, b, i, j, rfl, rfl, h⟩

theorem is_s5 (b : Fin 7) {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 21) (hj : 1 ≤ j)
    (hj' : j ≤ min i 13) : Is D.truth (s5 b i j) (j ≤ D.cntM b i) := by
  obtain ⟨h1, h2⟩ := getElem?_of_range cix13_range (mem_cpairs hi hi' hj hj')
  have hb := b.isLt
  simp only at h1 h2
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega),
    show (18593 + 195 * b.val + cix 13 i j - 18593) / 195 = b.val by omega,
    show (18593 + 195 * b.val + cix 13 i j - 18593) % 195 = cix 13 i j by omega, h1]
  constructor
  · rintro ⟨b', i', j', e, e', h⟩
    obtain rfl := Fin.ext e
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact h
  · exact fun h => ⟨b, i, j, rfl, rfl, h⟩

theorem is_a {u v : Fin 21} (h : u ≠ v) (b : Fin 7) : Is D.truth (a u v b) (D.Anti b u v) := by
  wlog huv : u < v generalizing u v
  · have := this h.symm (lt_of_le_of_ne (not_lt.1 huv) h.symm)
    unfold a at this ⊢
    rw [eix_comm, show D.Anti b u v ↔ D.Anti b v u from ⟨fun h => h.symm, fun h => h.symm⟩]
    exact this
  obtain ⟨h1, h2⟩ := eix_spec huv
  have hb := b.isLt
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega),
    show (19958 + 7 * eix u v + b.val - 19958) / 7 = eix u v by omega,
    show (19958 + 7 * eix u v + b.val - 19958) % 7 = b.val by omega, h1]
  constructor
  · rintro ⟨u', v', b', e, hb', ha⟩
    obtain rfl := Fin.ext hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ha
  · exact fun ha => ⟨u, v, b, rfl, rfl, ha⟩

theorem is_e {b v : ℕ} (hb : 4 ≤ b) (hb' : b ≤ 5) (hv : 1 ≤ v) (hv' : v ≤ 20) :
    Is D.truth (e b v) (D.Agree b v) := by
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  constructor
  · rintro ⟨b', v', h1, h2, h3, h4, h⟩
    obtain rfl : b' = b := by omega
    obtain rfl : v' = v := by omega
    exact h
  · exact fun h => ⟨b, v, hb, hv, hv', rfl, h⟩

theorem is_S {v z q : Fin 21} (hz : z ≠ v) (hq : q ≠ v) (hzq : z ≠ q) :
    Is D.truth (S v z q) (D.Same v z q) := by
  wlog hlt : z < q generalizing z q
  · have := this hq hz hzq.symm (lt_of_le_of_ne (not_lt.1 hlt) hzq.symm)
    unfold S at this ⊢
    rw [six_comm, Dec.Same.comm]
    exact this
  obtain ⟨h1, h2⟩ := six_spec hz hq hlt
  have hv := v.isLt
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (21468 + 190 * v.val + six v z q - 21468) / 190 = v.val by omega,
    show (21468 + 190 * v.val + six v z q - 21468) % 190 = six v z q by omega]
  constructor
  · rintro ⟨v', z', q', e, e', h⟩
    obtain rfl := Fin.ext e
    rw [h1] at e'
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact h
  · exact fun h => ⟨v, z, q, rfl, h1, h⟩

theorem is_h {v z q : Fin 21} (hz : z ≠ v) (hq : q ≠ v) (hqz : q ≠ z) (b : Fin 7) :
    Is D.truth (h v z q b) (D.Anti b v z ∧ D.Adj b z q ∧ D.Same v z q) := by
  have hv := v.isLt
  have hb := b.isLt
  refine is_cast (by omega) ?_
  unfold Dec.truth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  constructor
  · rintro ⟨v', z', q', b', hz', hq', hqz', e, h⟩
    have hb' := b'.isLt
    have hzl := z.isLt
    have hzl' := z'.isLt
    have hql := q.isLt
    have hql' := q'.isLt
    rw [Ne, Fin.ext_iff] at hz hq hqz hz' hq' hqz'
    have s1 : skip v z < 20 ∧ skip v' z' < 20 := by unfold skip; constructor <;> split_ifs <;> omega
    have s2 : skip2 v z q < 19 ∧ skip2 v' z' q' < 19 := by
      unfold skip2; constructor <;> split_ifs <;> omega
    obtain rfl : v' = v := Fin.ext (by omega)
    obtain rfl : b' = b := Fin.ext (by omega)
    obtain rfl : z' = z := by
      have : skip v' z' = skip v' z := by omega
      unfold skip at this; apply Fin.ext; split_ifs at this <;> omega
    obtain rfl : q' = q := by
      have : skip2 v' z' q' = skip2 v' z' q := by omega
      unfold skip2 at this; apply Fin.ext; split_ifs at this <;> omega
    exact h
  · exact fun h => ⟨v, z, q, b, hz, hq, hqz, rfl, h⟩

end K21
