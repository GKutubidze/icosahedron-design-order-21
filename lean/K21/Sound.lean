import K21.Truth

/-!
# Every reduced decomposition satisfies its formula

`sat_formula`: if `D` is in normal form, its block 0 is the representative of cube `c`, its apex
triple is `q`, blocks 4, 5, 6 are sorted, and the class numbers are restricted as in N4, then
`D.truth` satisfies every clause of `formula c q`. One lemma for each group of clauses.
-/

namespace K21
open Finset Enc

/-- The clause `C` has a true literal. -/
def Cl (τ : ℕ → Prop) (C : List ℤ) : Prop := ∃ l ∈ C, Holds τ l
/-- All clauses of `F` have a true literal. -/
def Sat (τ : ℕ → Prop) (F : List (List ℤ)) : Prop := ∀ C ∈ F, Cl τ C

section
variable {τ : ℕ → Prop} {α : Type}

theorem cl_nil : Cl τ [] ↔ False := by simp [Cl]
theorem cl_cons {l : ℤ} {C : List ℤ} : Cl τ (l :: C) ↔ Holds τ l ∨ Cl τ C := by simp [Cl]
theorem cl_append {C C' : List ℤ} : Cl τ (C ++ C') ↔ Cl τ C ∨ Cl τ C' := by
  simp [Cl, or_and_right, exists_or]
theorem cl_map {l : List α} {f : α → ℤ} : Cl τ (l.map f) ↔ ∃ a ∈ l, Holds τ (f a) := by simp [Cl]
theorem sat_nil : Sat τ [] ↔ True := by simp [Sat]
theorem sat_cons {C : List ℤ} {F : List (List ℤ)} : Sat τ (C :: F) ↔ Cl τ C ∧ Sat τ F := by
  simp [Sat]
theorem sat_append {F F' : List (List ℤ)} : Sat τ (F ++ F') ↔ Sat τ F ∧ Sat τ F' := by
  simp [Sat, or_imp, forall_and]
theorem sat_flatMap {l : List α} {f : α → List (List ℤ)} :
    Sat τ (l.flatMap f) ↔ ∀ a ∈ l, Sat τ (f a) := by
  simp only [Sat, List.mem_flatMap]
  exact ⟨fun h a ha C hC => h C ⟨a, ha, hC⟩, fun h C ⟨a, ha, hC⟩ => h a ha C hC⟩
theorem sat_map {l : List α} {f : α → List ℤ} : Sat τ (l.map f) ↔ ∀ a ∈ l, Cl τ (f a) := by
  simp [Sat]
end

/-- Rules that turn `Sat` of a clause list into a statement about literals. -/
macro "sat_simp" : tactic => `(tactic| simp only [sat_append, sat_flatMap, sat_map, sat_cons, sat_nil,
  cl_append, cl_cons, cl_nil, cl_map, or_false, and_true, Prod.forall])

/-! ### The counter -/

/-- The clauses of a counter hold if `s i j` means `j ≤ cnt i`, where `cnt i` is the number of true
literals among the first `i`. -/
theorem sat_counter {τ : ℕ → Prop} {s : ℕ → ℕ → ℤ} {cap : ℕ} {lits : List ℤ} {cnt : ℕ → ℕ}
    (h0 : cnt 0 = 0)
    (hl : ∀ i l, lits[i]? = some l →
      (Holds τ l ∧ cnt (i + 1) = cnt i + 1) ∨ (Holds τ (-l) ∧ cnt (i + 1) = cnt i))
    (hs : ∀ i j, 1 ≤ i → i ≤ lits.length → 1 ≤ j → j ≤ min i cap → Is τ (s i j) (j ≤ cnt i)) :
    Sat τ (counter s cap lits) := by
  have hle : ∀ i, i ≤ lits.length → cnt i ≤ i := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro hi
      rcases hl i _ (List.getElem?_eq_getElem hi) with ⟨-, h⟩ | ⟨-, h⟩ <;>
        have := ih (by omega) <;> omega
  unfold counter
  simp only [sat_flatMap, Prod.forall, List.mem_zipIdx_iff_getElem?, List.mem_range]
  intro l i hi j' hj'
  have hil : i < lits.length := (List.getElem?_eq_some_iff.1 hi).1
  have new := hs (i + 1) (j' + 1) (by omega) hil (by omega) (by omega)
  have hi' := hl i l hi
  have hc := hle i (by omega)
  simp only [sat_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- at least j before, so at least j now
    split_ifs with h
    · have old := hs i (j' + 1) (by omega) (by omega) (by omega) (by omega)
      simp only [sat_map, List.mem_singleton, forall_eq, cl_cons, cl_nil, or_false]
      rw [old.2, new.1]
      rcases hi' with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · simp [sat_nil]
  · -- l is true and at least j - 1 before
    sat_simp
    rw [new.1]
    rcases hi' with ⟨-, h⟩ | ⟨hl, -⟩
    · by_cases hj : 1 < j' + 1
      · have old := hs i j' (by omega) (by omega) (by omega) (by omega)
        simp only [hj, ite_true, cl_cons, cl_nil, or_false, Nat.add_sub_cancel]
        rw [old.2]; omega
      · exact Or.inl (Or.inr (by omega))
    · exact Or.inl (Or.inl hl)
  · sat_simp
    rw [new.2]
    rcases hi' with ⟨hl, -⟩ | ⟨-, h⟩
    · exact Or.inl (Or.inr hl)
    · split_ifs with hj
      · have old := hs i (j' + 1) (by omega) (by omega) (by omega) (by omega)
        simp only [cl_cons, cl_nil, or_false]
        rw [old.1]; omega
      · exact Or.inl (Or.inl (by omega))
  · by_cases hj : 1 < j' + 1
    · have old := hs i j' (by omega) (by omega) (by omega) (by omega)
      rw [ite_eq_left hj]
      sat_simp
      rw [new.2, Nat.add_sub_cancel, old.1]
      refine Or.inl ?_
      rcases hi' with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rw [ite_eq_right hj]; simp [sat_nil]

/-- The counts `countP p (take i L)` behave as `sat_counter` needs. -/
theorem countP_take_succ {α : Type} (L : List α) (p : α → Bool) {i : ℕ} {w : α}
    (h : L[i]? = some w) :
    (L.take (i + 1)).countP p = (L.take i).countP p + if p w then 1 else 0 := by
  rw [List.take_add_one, h, List.countP_append]
  simp [List.countP_cons]

theorem countP_V (p : Fin 21 → Prop) [DecidablePred p] :
    V.countP (fun w => decide (p w)) = (univ.filter p).card := by
  rw [List.countP_eq_length_filter]; rfl

theorem pairs_map {α β : Type} (f : α → β) (l : List α) :
    pairs (l.map f) = (pairs l).map fun p => (f p.1, f p.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairs, ih, Function.comp_def]

theorem triples_map {α β : Type} (f : α → β) (l : List α) :
    triples (l.map f) = (triples l).map fun p => (f p.1, f p.2.1, f p.2.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [triples, ih, pairs_map, Function.comp_def]

/-! ### The groups of clauses -/

variable {D : Dec}

theorem pairs_V {u v : Fin 21} (h : (u, v) ∈ pairs V) : u < v := (rel_of_mem_pairs V_sorted h).1

theorem sat_C1 : Sat D.truth C1 := by
  unfold C1; sat_simp
  intro u v h
  have huv := (pairs_V h).ne
  have hx := fun b => is_x (D := D) huv b
  have hy := is_y (D := D) huv
  simp only [(hx _).1, (hx _).2, hy.1, hy.2, or_false, not_false_eq_true, or_true, implies_true,
    and_true]
  refine ⟨?_, fun b c hbc => ?_⟩
  · obtain ⟨b, hb⟩ := D.exists_block huv
    exact ⟨b, mem_B b, hb⟩
  · have := (rel_of_mem_pairs B_sorted hbc).1.ne
    by_contra hh
    push Not at hh
    exact this (hh.1.block_unique hh.2)

theorem cntE_total (v : Fin 21) (b : Fin 7) : D.cntE v b 20 = if D.Mem b v then 5 else 0 := by
  have hlen : ∀ v : Fin 21, (V.filter (· ≠ v)).length = 20 := by decide +kernel
  unfold Dec.cntE
  rw [List.take_of_length_le (by rw [hlen]), List.countP_filter]
  have : V.countP (fun w => decide (D.Adj b v w) && decide (w ≠ v))
      = V.countP fun w => decide (D.Adj b v w) := by
    refine List.countP_congr fun w _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_iff_left_iff_imp]
    exact fun h => h.ne.symm
  rw [this, countP_V]
  split_ifs with h
  exacts [D.degree h, D.degree_zero h]

theorem sat_C2 : Sat D.truth C2 := by
  unfold C2
  simp only [sat_flatMap, sat_append]
  intro v _ b _
  have hlen : ((V.filter (· ≠ v)).map fun w : Fin 21 => x v w b).length = 20 := by
    rw [List.length_map]; revert v; decide +kernel
  refine ⟨sat_counter (cnt := D.cntE v b) (by simp [Dec.cntE]) ?_ ?_, ?_⟩
  · intro i l hi
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    have hwv : v ≠ w := by
      have := (List.mem_filter.1 (List.mem_of_getElem? hw)).2
      exact fun e => by simp [e] at this
    have hx := is_x (D := D) hwv b
    have hc := countP_take_succ _ (fun w => decide (D.Adj b v w)) hw
    by_cases ha : D.Adj b v w
    · exact Or.inl ⟨hx.1.2 ha, by simpa [Dec.cntE, ha] using hc⟩
    · exact Or.inr ⟨hx.2.2 ha, by simpa [Dec.cntE, ha] using hc⟩
  · intro i j h1 h2 h3 h4
    exact is_s2 v b h1 (hlen ▸ h2) h3 h4
  · have s6 := is_s2 (D := D) v b (i := 20) (j := 6) (by omega) (by omega) (by omega) (by omega)
    have s5 := is_s2 (D := D) v b (i := 20) (j := 5) (by omega) (by omega) (by omega) (by omega)
    have s1 := is_s2 (D := D) v b (i := 20) (j := 1) (by omega) (by omega) (by omega) (by omega)
    have hm := is_m (D := D) v b
    sat_simp
    rw [s6.2, s5.1, s1.2, hm.1, hm.2, cntE_total]
    split_ifs with h <;> simp [h]

theorem sat_C3 : Sat D.truth C3 := by
  unfold C3; sat_simp
  intro u v w h
  obtain ⟨h1, h2, h3, -⟩ := rel_of_mem_triples V_sorted h
  have hT := is_t (D := D) h1.ne h2.ne h3.ne
  have a1 := fun b => is_x (D := D) h1.ne b
  have a2 := fun b => is_x (D := D) h2.ne b
  have a3 := fun b => is_x (D := D) h3.ne b
  simp only [hT.1, hT.2, (a1 _).1, (a1 _).2, (a2 _).1, (a2 _).2, (a3 _).1, (a3 _).2,
    (is_y (D := D) h1.ne).2, (is_y (D := D) h2.ne).2, (is_y (D := D) h3.ne).2, not_false_eq_true,
    or_true, true_and]
  intro b _
  have key : D.Tri u v w → (D.Adj b u v ∨ D.Adj b u w ∨ D.Adj b v w) →
      D.Adj b u v ∧ D.Adj b u w ∧ D.Adj b v w := by
    rintro ⟨c, e1, e2, e3⟩ (h | h | h)
    · obtain rfl := h.block_unique e1; exact ⟨e1, e2, e3⟩
    · obtain rfl := h.block_unique e2; exact ⟨e1, e2, e3⟩
    · obtain rfl := h.block_unique e3; exact ⟨e1, e2, e3⟩
  have key' : D.Adj b u v → D.Adj b u w → D.Adj b v w → D.Tri u v w := fun e1 e2 e3 =>
    ⟨b, e1, e2, e3⟩
  tauto

/-- Every edge is in exactly two triangles. -/
theorem card_tri {u v : Fin 21} (h : u ≠ v) [DecidablePred (D.Tri u v)] :
    (univ.filter (D.Tri u v)).card = 2 := by
  obtain ⟨b, hb⟩ := D.exists_block h
  obtain ⟨i, j, rfl, rfl, hij⟩ := id hb
  rw [← ico_common i j hij, ← card_image_of_injective _ (D.inj b)]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    obtain rfl := hb.block_unique h1
    obtain ⟨k, rfl⟩ := h2.mem_right
    exact ⟨k, ⟨D.adj_pos.1 h2, D.adj_pos.1 h3⟩, rfl⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨b, hb, D.adj_pos.2 h1, D.adj_pos.2 h2⟩

theorem sat_C4 : Sat D.truth C4 := by
  classical
  unfold C4
  simp only [sat_flatMap, sat_append, sat_map, Prod.forall]
  intro u v h
  have huv := (pairs_V h).ne
  have hT : ∀ w, w ≠ u ∧ w ≠ v → Is D.truth (t u v w) (D.Tri u v w) := fun w hw =>
    is_t huv hw.1.symm hw.2.symm
  have hcard := card_tri (D := D) huv
  have hne : ∀ w, D.Tri u v w → w ≠ u ∧ w ≠ v := fun w ⟨b, _, h2, h3⟩ => ⟨h2.ne.symm, h3.ne.symm⟩
  constructor
  · -- at least two
    intro i _
    obtain ⟨w₁, w₂, h12, hw⟩ := card_eq_two.1 hcard
    have hw1 : D.Tri u v w₁ := by
      have : w₁ ∈ univ.filter (D.Tri u v) := by simp [hw]
      simpa using this
    have hw2 : D.Tri u v w₂ := by
      have : w₂ ∈ univ.filter (D.Tri u v) := by simp [hw]
      simpa using this
    have hmem : ∀ w, D.Tri u v w → w ∈ V.filter fun w => w ≠ u ∧ w ≠ v := fun w hw =>
      List.mem_filter.2 ⟨mem_V w, by simpa using hne w hw⟩
    obtain ⟨i₁, hi1⟩ := List.mem_iff_getElem?.1 (hmem _ hw1)
    obtain ⟨i₂, hi2⟩ := List.mem_iff_getElem?.1 (hmem _ hw2)
    have hi12 : i₁ ≠ i₂ := by
      rintro rfl
      rw [hi1] at hi2
      exact h12 (Option.some.inj hi2)
    rw [cl_cons]
    refine Or.inr ?_
    have pick : ∀ w k, D.Tri u v w → (V.filter fun w => w ≠ u ∧ w ≠ v)[k]? = some w → k ≠ i →
        Cl D.truth (((V.filter fun w => w ≠ u ∧ w ≠ v).map fun w : Fin 21 => t u v w).eraseIdx i) := by
      intro w k hw hk hki
      refine ⟨t u v w, List.mem_eraseIdx_iff_getElem?.2 ⟨k, hki, ?_⟩, (hT w (hne w hw)).1.2 hw⟩
      rw [List.getElem?_map, hk]; rfl
    by_cases hi : i₁ = i
    · exact pick w₂ i₂ hw2 hi2 (by omega)
    · exact pick w₁ i₁ hw1 hi1 hi
  · -- at most two
    intro p q r hpqr
    rw [triples_map, List.mem_map] at hpqr
    obtain ⟨⟨w₁, w₂, w₃⟩, hw, e⟩ := hpqr
    obtain ⟨rfl, rfl, rfl⟩ : t u v w₁ = p ∧ t u v w₂ = q ∧ t u v w₃ = r := by simpa using e
    obtain ⟨h12, h13, h23, m1, m2, m3⟩ := rel_of_mem_triples (V_sorted.filter _) hw
    have ne' : ∀ w, w ∈ V.filter (fun w => w ≠ u ∧ w ≠ v) → w ≠ u ∧ w ≠ v := fun w hw => by
      simpa using (List.mem_filter.1 hw).2
    sat_simp
    rw [(hT _ (ne' _ m1)).2, (hT _ (ne' _ m2)).2, (hT _ (ne' _ m3)).2]
    by_contra hh
    push Not at hh
    have h3 : ({w₁, w₂, w₃} : Finset (Fin 21)).card = 3 :=
      card_eq_three.2 ⟨_, _, _, h12.ne, h13.ne, h23.ne, rfl⟩
    have hsub : ({w₁, w₂, w₃} : Finset (Fin 21)) ⊆ univ.filter (D.Tri u v) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      simp only [mem_filter, mem_univ, true_and]
      rcases hw with rfl | rfl | rfl
      exacts [hh.1, hh.2.1, hh.2.2]
    have := card_le_card hsub
    omega

theorem cntM_total (b : Fin 7) : D.cntM b 21 = 12 := by
  unfold Dec.cntM
  rw [List.take_of_length_le (by simp [V]), countP_V]
  have : univ.filter (D.Mem b) = univ.image (D.e b) := by ext v; simp [Dec.Mem]
  rw [this, card_image_of_injective _ (D.inj b)]; simp

theorem sat_C5 : Sat D.truth C5 := by
  unfold C5
  simp only [sat_flatMap, sat_append]
  intro b _
  have hlen : (V.map fun v : Fin 21 => m v b).length = 21 := by simp [V]
  refine ⟨sat_counter (cnt := D.cntM b) (by simp [Dec.cntM]) ?_ ?_, ?_⟩
  · intro i l hi
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨v, hv, rfl⟩ := hi
    have hm := is_m (D := D) v b
    have hc := countP_take_succ _ (fun v => decide (D.Mem b v)) hv
    by_cases ha : D.Mem b v
    · exact Or.inl ⟨hm.1.2 ha, by simpa [Dec.cntM, ha] using hc⟩
    · exact Or.inr ⟨hm.2.2 ha, by simpa [Dec.cntM, ha] using hc⟩
  · intro i j h1 h2 h3 h4
    exact is_s5 b h1 (hlen ▸ h2) h3 h4
  · have s12 := is_s5 (D := D) b (i := 21) (j := 12) (by omega) (by omega) (by omega) (by omega)
    have s13 := is_s5 (D := D) b (i := 21) (j := 13) (by omega) (by omega) (by omega) (by omega)
    sat_simp
    rw [s12.1, s13.2, cntM_total]
    omega

theorem sat_C6 : Sat D.truth C6 := by
  unfold C6
  simp only [sat_flatMap, sat_append, sat_map]
  intro v _
  have hm := fun b => is_m (D := D) v b
  have h4 := D.four_blocks v
  have hcard : ∀ {k S}, S ∈ combos k B → S.toFinset.card = k := by
    intro k S hS
    obtain ⟨h1, h2⟩ := sublist_of_mem_combos hS
    rw [List.toFinset_card_of_nodup (h1.nodup (List.nodup_finRange 7)), h2]
  constructor
  · intro S hS
    rw [cl_map]
    by_contra hh
    push Not at hh
    have hsub : S.toFinset ⊆ univ.filter fun b => D.Mem b v := by
      intro b hb
      have := hh b (List.mem_toFinset.1 hb)
      rw [(hm b).2, not_not] at this
      simpa using this
    have := card_le_card hsub
    rw [hcard hS] at this
    omega
  · intro S hS
    rw [cl_map]
    by_contra hh
    push Not at hh
    have hsub : S.toFinset ⊆ univ.filter fun b => ¬ D.Mem b v := by
      intro b hb
      have := hh b (List.mem_toFinset.1 hb)
      rw [(hm b).1] at this
      simpa using this
    have h1 := card_le_card hsub
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (fun b => D.Mem b v)
    rw [hcard hS] at h1
    simp only [card_univ, Fintype.card_fin] at h2
    omega

/-- Every other point of a block is joined to one of two antipodes. -/
theorem Dec.Anti.cover {b : Fin 7} {u v w : Fin 21} (h : D.Anti b u v) (hw : D.Mem b w)
    (hu : w ≠ u) (hv : w ≠ v) : D.Adj b u w ∨ D.Adj b v w := by
  obtain ⟨i, rfl⟩ := h.1
  obtain ⟨j, rfl⟩ := h.2.1
  obtain ⟨k, rfl⟩ := hw
  obtain rfl := D.anti_pos.1 h
  rw [D.adj_pos, D.adj_pos]
  exact ico_cover i k (fun e => hu (by rw [e])) (fun e => hv (by rw [e]))

theorem sat_C7 : Sat D.truth C7 := by
  unfold C7
  simp only [sat_append]
  constructor
  · simp only [sat_flatMap, sat_append, sat_map, sat_cons, sat_nil, and_true, cl_cons, cl_map]
    intro v _ b _
    have ha := fun (z : Fin 21) (hz : v ≠ z) => is_a (D := D) hz b
    have hmem : ∀ z, z ∈ V.filter (· ≠ v) ↔ v ≠ z := by
      intro z
      rw [List.mem_filter]
      simp only [mem_V, true_and, decide_eq_true_eq]
      exact ne_comm
    constructor
    · rw [(is_m v b).2]
      by_cases h : D.Mem b v
      · obtain ⟨z, hz, -⟩ := D.existsUnique_anti h
        exact Or.inr ⟨z, (hmem z).2 hz.2.2.1, (ha z hz.2.2.1).1.2 hz⟩
      · exact Or.inl h
    · rw [pairs_map]
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro ⟨p, q⟩ ⟨z, z'⟩ hzz e
      obtain ⟨rfl, rfl⟩ : a v z b = p ∧ a v z' b = q := by simpa using e
      obtain ⟨h1, h2, h3⟩ := rel_of_mem_pairs (V_sorted.filter _) hzz
      sat_simp
      rw [(ha z ((hmem z).1 h2)).2, (ha z' ((hmem z').1 h3)).2]
      by_contra hh
      push Not at hh
      exact h1.ne ((D.existsUnique_anti hh.1.1).unique hh.1 hh.2)
  · sat_simp
    intro u v h b _
    have huv := (pairs_V h).ne
    have hA := is_a (D := D) huv b
    rw [hA.2, (is_m u b).1, (is_m v b).1, (is_x huv b).2]
    refine ⟨⟨?_, ?_, ?_⟩, fun w hw => ?_⟩
    · by_cases h : D.Anti b u v
      exacts [Or.inr h.1, Or.inl h]
    · by_cases h : D.Anti b u v
      exacts [Or.inr h.2.1, Or.inl h]
    · by_cases h : D.Anti b u v
      exacts [Or.inr h.2.2.2.1, Or.inl h]
    · obtain ⟨hwu, hwv⟩ : w ≠ u ∧ w ≠ v := by simpa using (List.mem_filter.1 hw).2
      have x1 := is_x (D := D) hwu.symm b
      have x2 := is_x (D := D) hwv.symm b
      rw [x1.2, x2.2, x1.1, x2.1, (is_m w b).2]
      by_cases h : D.Anti b u v
      · refine ⟨?_, ?_⟩
        · by_contra hh
          push Not at hh
          exact h.2.2.2.2 w ⟨hh.2.1, hh.2.2.symm⟩
        · by_cases hw : D.Mem b w
          · exact Or.inr (Or.inr (h.cover hw hwu hwv))
          · exact Or.inr (Or.inl hw)
      · exact ⟨Or.inl h, Or.inl h⟩

theorem sat_N1 (hD : NF D) : Sat D.truth N1 := by
  unfold N1; sat_simp
  refine ⟨fun i hi j hj => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have h := hD.adj_zero ⟨i, hi⟩ ⟨j, hj⟩
    exact (is_x h.ne _).1.2 h
  · have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have h := hD.adj_pent ⟨i, hi⟩ ⟨j, hj⟩
    have h' := (is_x h.ne _).1.2 h
    have e : ((⟨j, hj⟩ + 1 : Fin 5) : ℕ) = (j + 1) % 5 := by simp [Fin.val_add]
    simp only [pt, bl, e] at h'
    exact h'
  · exact (is_m (D := D) 0 4).2.2 (hD.off 4 (by decide))
  · exact (is_m (D := D) 0 5).2.2 (hD.off 5 (by decide))
  · exact (is_m (D := D) 0 6).2.2 (hD.off 6 (by decide))

theorem sat_N2 (hD : NF D) {c : Fin 23} (hc : HasRing D c) : Sat D.truth (N2 (rep c)) := by
  unfold N2; sat_simp
  intro u v h
  have hx := is_x (D := D) (pairs_V h).ne 0
  have hi := hD.adj_zero_iff hc u v
  simp only [Bool.or_eq_true, List.contains_iff_mem]
  split_ifs with hh
  · exact hx.1.2 (hi.2 hh)
  · exact hx.2.2 (fun h => hh (hi.1 h))

/-- The clauses of N3 for two consecutive blocks and one point. -/
theorem sat_row {b : ℕ} {b₁ b₂ : Fin 7} (h₁ : b₁.val = b) (h₂ : b₂.val = b + 1) (hb : 4 ≤ b)
    (hb' : b ≤ 5) (h01 : ¬ D.Mem b₁ 0) (h02 : ¬ D.Mem b₂ 0) (hle : row D b₂ ≤ row D b₁) {v : ℕ}
    (hv : 1 ≤ v) (hv' : v ≤ 20) :
    let pre := if v = 1 then [] else [-e b (v - 1)]
    Cl D.truth (pre ++ [m v b, -m v (b + 1)]) ∧
      Cl D.truth (pre ++ [m v b, m v (b + 1), e b v]) ∧
      Cl D.truth (pre ++ [-m v b, -m v (b + 1), e b v]) := by
  intro pre
  let w : Fin 21 := ⟨v, by omega⟩
  have hp : Is D.truth (m v b) (D.Mem b₁ w) := h₁ ▸ is_m w b₁
  have hq : Is D.truth (m v (b + 1)) (D.Mem b₂ w) := h₂ ▸ is_m w b₂
  have hb₁ : Fin.ofNat 7 b = b₁ := Fin.ext (by simp [Fin.ofNat, ← h₁, Nat.mod_eq_of_lt b₁.isLt])
  have hb₂ : Fin.ofNat 7 (b + 1) = b₂ :=
    Fin.ext (by simp [Fin.ofNat, ← h₂, Nat.mod_eq_of_lt b₂.isLt])
  have he := is_e (D := D) hb hb' hv hv'
  -- either the rows differ before `v`, or they agree
  have key : Cl D.truth pre ∨
      ∀ i : Fin 21, 1 ≤ i.val → i.val < v → (D.Mem b₁ i ↔ D.Mem b₂ i) := by
    by_cases h1 : v = 1
    · exact Or.inr fun i hi hi' => by omega
    · have he' := is_e (D := D) hb hb' (v := v - 1) (by omega) (by omega)
      by_cases ha : D.Agree b (v - 1)
      · refine Or.inr fun i hi hi' => ?_
        have := ha i hi (by omega)
        rwa [hb₁, hb₂] at this
      · refine Or.inl ?_
        simp only [pre, h1, ite_false, cl_cons, cl_nil, or_false]
        exact he'.2.2 ha
  simp only [cl_append, cl_cons, cl_nil, or_false, hp.1, hp.2, hq.1, hq.2, he.1]
  rcases key with h | h
  · exact ⟨Or.inl h, Or.inl h, Or.inl h⟩
  have agree : (D.Mem b₁ w ↔ D.Mem b₂ w) → D.Agree b v := by
    intro hw i hi hi'
    rw [hb₁, hb₂]
    rcases Nat.lt_or_ge i.val v with hlt | hge
    · exact h i hi hlt
    · obtain rfl : i = w := Fin.ext (by simp [w]; omega)
      exact hw
  refine ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_⟩
  · by_contra hh
    push Not at hh
    refine absurd hle (not_le_of_gt ?_)
    refine ⟨w, fun j hj => ?_, ?_⟩
    · change decide (D.Mem b₁ j) = decide (D.Mem b₂ j)
      rcases Nat.eq_zero_or_pos j.val with h0 | h0
      · obtain rfl : j = 0 := Fin.ext h0
        simp [h01, h02]
      · simp [h j h0 hj]
    · change decide (D.Mem b₁ w) < decide (D.Mem b₂ w)
      simp [hh.1, hh.2]
  · by_cases h1 : D.Mem b₁ w
    · exact Or.inl h1
    · by_cases h2 : D.Mem b₂ w
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (agree (by simp [h1, h2])))
  · by_cases h1 : D.Mem b₁ w
    · by_cases h2 : D.Mem b₂ w
      · exact Or.inr (Or.inr (agree (by simp [h1, h2])))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1

theorem sat_N3 (hD : NF D) (hs : Sorted D) : Sat D.truth N3 := by
  have h4 := hD.off 4 (by decide)
  have h5 := hD.off 5 (by decide)
  have h6 := hD.off 6 (by decide)
  unfold N3
  simp only [sat_flatMap, sat_cons, sat_nil, and_true]
  intro b hb v' hv'
  have hv' := List.mem_range.1 hv'
  have hb : b = 4 ∨ b = 5 := by simpa using hb
  rcases hb with rfl | rfl
  · exact sat_row (b₁ := 4) (b₂ := 5) rfl rfl (by omega) (by omega) h4 h5 hs.1 (by omega) (by omega)
  · exact sat_row (b₁ := 5) (b₂ := 6) rfl rfl (by omega) (by omega) h5 h6 hs.2 (by omega) (by omega)

theorem nPoint_iff {b : Fin 7} {v z q : Fin 21} (hz : D.Anti b v z) :
    D.NPoint b v q ↔ D.Adj b z q ∧ D.Same v z q := by
  constructor
  · rintro ⟨z', c, h1, h2, h3, h4⟩
    obtain rfl := (D.existsUnique_anti hz.1).unique h1 hz
    exact ⟨h2, c, h3, h4⟩
  · rintro ⟨h2, c, h3, h4⟩
    exact ⟨z, c, hz, h2, h3, h4⟩

theorem sat_N4 {no0 : Bool} (h2 : ∀ b v, D.Mem b v → D.n b v ≠ 2)
    (h0 : no0 = true → ∀ b v, D.Mem b v → D.n b v ≠ 0) : Sat D.truth (N4 no0) := by
  classical
  unfold N4
  simp only [sat_append]
  constructor
  · sat_simp
    intro v _ z q hzq
    obtain ⟨hlt, hz, hq⟩ := rel_of_mem_pairs (V_sorted.filter _) hzq
    have hz : z ≠ v := by simpa using (List.mem_filter.1 hz).2
    have hq : q ≠ v := by simpa using (List.mem_filter.1 hq).2
    have hS := is_S (D := D) hz hq hlt.ne
    have x1 := fun b => is_x (D := D) hz.symm b
    have x2 := fun b => is_x (D := D) hq.symm b
    simp only [hS.1, hS.2, (x1 _).1, (x1 _).2, (x2 _).1, (x2 _).2, (is_y (D := D) hz.symm).2,
      (is_y (D := D) hq.symm).2, not_false_eq_true, or_true, true_and]
    intro b _
    have k1 : D.Adj b v z → D.Adj b v q → D.Same v z q := fun e1 e2 => ⟨b, e1, e2⟩
    have k2 : D.Same v z q → (D.Adj b v z ↔ D.Adj b v q) := by
      rintro ⟨c, e1, e2⟩
      constructor
      · intro h; obtain rfl := h.block_unique e1; exact e2
      · intro h; obtain rfl := h.block_unique e2; exact e1
    tauto
  · simp only [sat_flatMap, sat_append]
    intro v _ z hz b _
    have hz : z ≠ v := by simpa using (List.mem_filter.1 hz).2
    have hqs : ∀ q, q ∈ V.filter (fun q => q ≠ v ∧ q ≠ z) ↔ q ≠ v ∧ q ≠ z := by
      intro q; simp [mem_V]
    have hh := fun q (hq : q ≠ v ∧ q ≠ z) => is_h (D := D) hz hq.1 hq.2 b
    have hA := is_a (D := D) hz.symm b
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · sat_simp
      intro q hq
      have hq := (hqs q).1 hq
      have hx := is_x (D := D) hq.2.symm b
      have hS := is_S (D := D) hz hq.1 hq.2.symm
      rw [(hh q hq).1, (hh q hq).2, hA.1, hA.2, hx.1, hx.2, hS.1, hS.2]
      tauto
    · rw [sat_map, pairs_map]
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro ⟨p, p'⟩ ⟨q, q'⟩ hqq e
      obtain ⟨rfl, rfl⟩ : h v z q b = p ∧ h v z q' b = p' := by simpa using e
      obtain ⟨hlt, m1, m2⟩ := rel_of_mem_pairs (V_sorted.filter _) hqq
      sat_simp
      rw [(hh q ((hqs q).1 m1)).2, (hh q' ((hqs q').1 m2)).2]
      by_contra hc
      push Not at hc
      obtain ⟨⟨hz, e1, e2⟩, ⟨-, e1', e2'⟩⟩ := hc
      have hn := h2 b v hz.1
      have hn' := D.n_le_two b v
      have hle : (univ.filter (D.NPoint b v)).card ≤ 1 := by
        have : D.n b v = (univ.filter (D.NPoint b v)).card := by
          unfold Dec.n; congr
        omega
      exact hlt.ne (card_le_one.1 hle q (by simpa using (nPoint_iff hz).2 ⟨e1, e2⟩) q'
        (by simpa using (nPoint_iff hz).2 ⟨e1', e2'⟩))
    · cases no0 with
      | false => simp [sat_nil]
      | true =>
        simp only [ite_true]
        sat_simp
        rw [hA.2]
        by_cases hz' : D.Anti b v z
        · refine Or.inr ?_
          have hn := h0 rfl b v hz'.1
          have hne : (univ.filter (D.NPoint b v)).Nonempty := by
            refine card_pos.1 (Nat.pos_of_ne_zero fun he => hn ?_)
            unfold Dec.n; convert he
          obtain ⟨q, hq⟩ := hne
          have hq := (nPoint_iff hz').1 (by simpa using hq)
          have hqz : q ≠ v ∧ q ≠ z := by
            refine ⟨?_, hq.1.ne.symm⟩
            rintro rfl
            exact hz'.2.2.2.1 hq.1.symm
          exact ⟨q, (hqs q).2 hqz, (hh q hqz).1.2 ⟨hz', hq⟩⟩
        · exact Or.inl (Or.inl hz')

/-- The three unit clauses of a subcase. -/
theorem sat_units (hD : NF D) {q : ℕ × ℕ × ℕ} (hq : HasApex D q) : Sat D.truth (units q) := by
  have key : ∀ j : Fin 5, Holds D.truth (t (pt 1 j) (pt 1 (j + 1)) (D.e 1 (low j))) := by
    intro j
    have r1 : D.e 1 (up j) = pt 1 j := hD.ring 1 j
    have r2 : D.e 1 (up (j + 1)) = pt 1 (j + 1) := hD.ring 1 (j + 1)
    have e1 : D.Adj 1 (pt 1 j) (pt 1 (j + 1)) := hD.adj_pent 1 j
    have e2 : D.Adj 1 (pt 1 j) (D.e 1 (low j)) := by
      rw [← r1]; exact D.adj_pos.2 (icoAdj_low_up j).1
    have e3 : D.Adj 1 (pt 1 (j + 1)) (D.e 1 (low j)) := by
      rw [← r2]; exact D.adj_pos.2 (icoAdj_low_up j).2
    exact (is_t e1.ne e2.ne e3.ne).1.2 ⟨1, e1, e2, e3⟩
  unfold units; sat_simp
  rw [← hq.1, ← hq.2.1, ← hq.2.2]
  exact ⟨key 1, key 2, key 3⟩

/-- **Soundness of the encoder.** -/
theorem sat_formula (hD : NF D) {c : Fin 23} (hc : HasRing D c) {q : ℕ × ℕ × ℕ} (hq : HasApex D q)
    (hs : Sorted D) (h2 : cls c ≠ 2 → ∀ b v, D.Mem b v → D.n b v ≠ 2)
    (h0 : cls c = 1 → ∀ b v, D.Mem b v → D.n b v ≠ 0) : Sat D.truth (formula c q) := by
  unfold formula base
  simp only [sat_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sat_C1, sat_C2⟩, sat_C3⟩, sat_C4⟩, sat_C5⟩, sat_C6⟩, sat_C7⟩, sat_N1 hD⟩,
    sat_N2 hD hc⟩, sat_N3 hD hs⟩, ?_⟩, sat_units hD hq⟩
  split_ifs with h
  · simp [sat_nil]
  · exact sat_N4 (h2 h) (fun h1 => h0 (by simpa using h1))

end K21
