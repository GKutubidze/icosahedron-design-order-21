import K21.Sound

/-!
# The formulas are well-formed DIMACS

Every literal of `formula c q` is nonzero, so no clause is cut short in the printed file, and its
variable number is at most `nvars c`, the number in the header. Not used by the main theorem; it is
part of the link between `formula c q` and the file that was checked (see `TRUST.md`).
-/

namespace K21
open Enc

/-- `l` can be written in a DIMACS file with `N` variables. -/
def Wf (N : ℕ) (l : ℤ) : Prop := l ≠ 0 ∧ l.natAbs ≤ N
/-- All literals of the clause are well-formed. -/
def CWf (N : ℕ) (C : List ℤ) : Prop := ∀ l ∈ C, Wf N l
/-- All literals of the formula are well-formed. -/
def FWf (N : ℕ) (F : List (List ℤ)) : Prop := ∀ C ∈ F, CWf N C

section
variable {N : ℕ} {α : Type}

theorem wf_neg {l : ℤ} : Wf N (-l) ↔ Wf N l := by simp [Wf]
theorem wf_cast {n : ℕ} (h : 0 < n) (h' : n ≤ N) : Wf N ((n : ℕ) : ℤ) := by
  constructor
  · omega
  · simpa using h'
theorem cwf_nil : CWf N [] ↔ True := by simp [CWf]
theorem cwf_cons {l : ℤ} {C : List ℤ} : CWf N (l :: C) ↔ Wf N l ∧ CWf N C := by simp [CWf]
theorem cwf_append {C C' : List ℤ} : CWf N (C ++ C') ↔ CWf N C ∧ CWf N C' := by
  simp [CWf, or_imp, forall_and]
theorem cwf_map {l : List α} {f : α → ℤ} : CWf N (l.map f) ↔ ∀ a ∈ l, Wf N (f a) := by simp [CWf]
theorem fwf_nil : FWf N [] ↔ True := by simp [FWf]
theorem fwf_cons {C : List ℤ} {F : List (List ℤ)} : FWf N (C :: F) ↔ CWf N C ∧ FWf N F := by
  simp [FWf]
theorem fwf_append {F F' : List (List ℤ)} : FWf N (F ++ F') ↔ FWf N F ∧ FWf N F' := by
  simp [FWf, or_imp, forall_and]
theorem fwf_flatMap {l : List α} {f : α → List (List ℤ)} :
    FWf N (l.flatMap f) ↔ ∀ a ∈ l, FWf N (f a) := by
  simp only [FWf, List.mem_flatMap]
  exact ⟨fun h a ha C hC => h C ⟨a, ha, hC⟩, fun h C ⟨a, ha, hC⟩ => h a ha C hC⟩
theorem fwf_map {l : List α} {f : α → List ℤ} : FWf N (l.map f) ↔ ∀ a ∈ l, CWf N (f a) := by
  simp [FWf]
theorem FWf.mono {N' : ℕ} {F : List (List ℤ)} (h : FWf N F) (hN : N ≤ N') : FWf N' F :=
  fun C hC l hl => ⟨(h C hC l hl).1, (h C hC l hl).2.trans hN⟩
end

theorem eix_le : ∀ u < 21, ∀ v < 21, eix u v ≤ 210 := by decide +kernel
theorem tix_le : ∀ u < 21, ∀ v < 21, ∀ w < 21, tix u v w ≤ 1660 := by decide +kernel
theorem six_le : ∀ v < 21, ∀ z < 21, ∀ q < 21, six v z q ≤ 250 := by decide +kernel
theorem cix6_le : ∀ i < 21, ∀ j < 7, cix 6 i j ≤ 110 := by decide +kernel
theorem cix13_le : ∀ i < 22, ∀ j < 14, cix 13 i j ≤ 210 := by decide +kernel

theorem wf_x {u v b : ℕ} (hu : u < 21) (hv : v < 21) (hb : b < 7) : Wf 21467 (x u v b) := by
  have := eix_le u hu v hv; exact wf_cast (by omega) (by omega)
theorem wf_y {u v : ℕ} (hu : u < 21) (hv : v < 21) : Wf 21467 (y u v) := by
  have := eix_le u hu v hv; exact wf_cast (by omega) (by omega)
theorem wf_m {v b : ℕ} (hv : v < 21) (hb : b < 7) : Wf 21467 (m v b) :=
  wf_cast (by omega) (by omega)
theorem wf_t {u v w : ℕ} (hu : u < 21) (hv : v < 21) (hw : w < 21) : Wf 21467 (t u v w) := by
  have := tix_le u hu v hv w hw; exact wf_cast (by omega) (by omega)
theorem wf_s2 {v b i j : ℕ} (hv : v < 21) (hb : b < 7) (hi : i < 21) (hj : j < 7) :
    Wf 21467 (s2 v b i j) := by
  have := cix6_le i hi j hj; exact wf_cast (by omega) (by omega)
theorem wf_s5 {b i j : ℕ} (hb : b < 7) (hi : i < 22) (hj : j < 14) : Wf 21467 (s5 b i j) := by
  have := cix13_le i hi j hj; exact wf_cast (by omega) (by omega)
theorem wf_a {u v b : ℕ} (hu : u < 21) (hv : v < 21) (hb : b < 7) : Wf 21467 (a u v b) := by
  have := eix_le u hu v hv; exact wf_cast (by omega) (by omega)
theorem wf_e {b v : ℕ} (hb : b < 6) (hv : v < 21) : Wf 21467 (e b v) :=
  wf_cast (by omega) (by omega)
theorem wf_S {v z q : ℕ} (hv : v < 21) (hz : z < 21) (hq : q < 21) : Wf 81317 (S v z q) := by
  have := six_le v hv z hz q hq; exact wf_cast (by omega) (by omega)
theorem wf_h {v z q b : ℕ} (hv : v < 21) (hz : z < 21) (hq : q < 21) (hb : b < 7) (h1 : z ≠ v)
    (h2 : q ≠ v) (h3 : q ≠ z) : Wf 81317 (h v z q b) := by
  have e1 : skip v z ≤ 19 := by unfold skip; split_ifs <;> omega
  have e2 : skip2 v z q ≤ 18 := by unfold skip2; split_ifs <;> omega
  exact wf_cast (by omega) (by omega)

theorem wf_mono {l : ℤ} (h : Wf 21467 l) : Wf 81317 l := ⟨h.1, h.2.trans (by norm_num)⟩

/-- Rules that turn `FWf` of a clause list into statements about its literals. -/
macro "wf_simp" : tactic => `(tactic| simp only [fwf_append, fwf_flatMap, fwf_map, fwf_cons, fwf_nil,
  cwf_append, cwf_cons, cwf_nil, cwf_map, wf_neg, and_true, true_and, Prod.forall])

/-- Closes a goal `Wf 21467 l` for the variables used outside N4. -/
macro "wf_leaf" : tactic => `(tactic| first
  | exact wf_x (by omega) (by omega) (by omega) | exact wf_y (by omega) (by omega)
  | exact wf_m (by omega) (by omega) | exact wf_t (by omega) (by omega) (by omega)
  | exact wf_a (by omega) (by omega) (by omega) | exact wf_e (by omega) (by omega)
  | exact wf_s2 (by omega) (by omega) (by omega) (by omega)
  | exact wf_s5 (by omega) (by omega) (by omega))

theorem wf_counter {N : ℕ} {s : ℕ → ℕ → ℤ} {cap : ℕ} {lits : List ℤ} (hl : CWf N lits)
    (hs : ∀ i j, i ≤ lits.length → j ≤ cap → Wf N (s i j)) : FWf N (counter s cap lits) := by
  unfold counter
  simp only [fwf_flatMap, Prod.forall, List.mem_zipIdx_iff_getElem?, List.mem_range]
  intro l i hi j' hj'
  have hil : i < lits.length := (List.getElem?_eq_some_iff.1 hi).1
  have h1 := hs (i + 1) (j' + 1) hil (by omega)
  have h2 := hs i (j' + 1) (by omega) (by omega)
  have h3 := hs i j' (by omega) (by omega)
  have h4 := hl l (List.mem_of_getElem? hi)
  split_ifs <;> simp [fwf_cons, fwf_nil, cwf_cons, cwf_nil, wf_neg, h1, h2, h3, h4]

theorem mem_of_mem_triples {α : Type} {l : List α} {a b c : α} (h : (a, b, c) ∈ triples l) :
    a ∈ l ∧ b ∈ l ∧ c ∈ l :=
  (rel_of_mem_triples (R := fun _ _ => True) (List.pairwise_of_forall fun _ _ => trivial) h).2.2.2
theorem mem_of_mem_pairs {α : Type} {l : List α} {a b : α} (h : (a, b) ∈ pairs l) :
    a ∈ l ∧ b ∈ l :=
  (rel_of_mem_pairs (R := fun _ _ => True) (List.pairwise_of_forall fun _ _ => trivial) h).2

theorem wf_C1 : FWf 21467 C1 := by
  unfold C1; wf_simp
  intro u v _
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intros <;>
    first | wf_leaf | (constructor <;> wf_leaf)

theorem wf_C2 : FWf 21467 C2 := by
  unfold C2
  simp only [fwf_flatMap, fwf_append]
  intro v _ b _
  refine ⟨wf_counter ?_ fun i j hi hj => ?_, ?_⟩
  · wf_simp; intros; wf_leaf
  · have h20 : ∀ v : Fin 21, (V.filter (· ≠ v)).length = 20 := by decide +kernel
    rw [List.length_map, h20] at hi
    wf_leaf
  · wf_simp; refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> wf_leaf

theorem wf_C3 : FWf 21467 C3 := by
  unfold C3; wf_simp
  intro u v w _
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, fun b _ => ?_⟩
  all_goals try wf_leaf
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩ <;> wf_leaf

theorem wf_C4 : FWf 21467 C4 := by
  unfold C4
  simp only [fwf_flatMap, fwf_append, fwf_map, Prod.forall]
  intro u v _
  have hts : CWf 21467 ((V.filter fun w => w ≠ u ∧ w ≠ v).map fun w : Fin 21 => t u v w) := by
    wf_simp; intros; wf_leaf
  constructor
  · intro i _
    rw [cwf_cons]
    exact ⟨by wf_leaf, fun l hl => hts l (List.mem_of_mem_eraseIdx hl)⟩
  · intro p q r h
    obtain ⟨h1, h2, h3⟩ := mem_of_mem_triples h
    wf_simp
    exact ⟨hts _ h1, hts _ h2, hts _ h3⟩

theorem wf_C5 : FWf 21467 C5 := by
  unfold C5
  simp only [fwf_flatMap, fwf_append]
  intro b _
  refine ⟨wf_counter ?_ fun i j hi hj => ?_, ?_⟩
  · wf_simp; intros; wf_leaf
  · have hlen : (V.map fun v : Fin 21 => m v b).length = 21 := by simp [V]
    wf_leaf
  · wf_simp; constructor <;> wf_leaf

theorem wf_C6 : FWf 21467 C6 := by
  unfold C6; wf_simp
  intro v _
  constructor <;> intros <;> wf_leaf

theorem wf_C7 : FWf 21467 C7 := by
  unfold C7
  simp only [fwf_append]
  constructor
  · simp only [fwf_flatMap, fwf_append, fwf_map, fwf_cons, fwf_nil, and_true, cwf_cons, Prod.forall]
    intro v _ b _
    have hrow : CWf 21467 ((V.filter (· ≠ v)).map fun w : Fin 21 => a v w b) := by
      wf_simp; intros; wf_leaf
    refine ⟨⟨by rw [wf_neg]; wf_leaf, hrow⟩, fun p q h => ?_⟩
    obtain ⟨h1, h2⟩ := mem_of_mem_pairs h
    simp only [wf_neg, cwf_nil, and_true]
    exact ⟨hrow _ h1, hrow _ h2⟩
  · wf_simp
    intro u v _ b _
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, fun w _ => ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;> wf_leaf

theorem wf_N1 : FWf 21467 N1 := by
  unfold N1; wf_simp
  refine ⟨fun i hi j hj => ?_, ?_, ?_, ?_⟩
  · have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have := Nat.mod_lt (j + 1) (show 5 > 0 by norm_num)
    constructor <;> wf_leaf
  all_goals wf_leaf

theorem wf_N2 (q : List ℕ) : FWf 21467 (N2 q) := by
  unfold N2; wf_simp
  intro u v _
  split_ifs
  · wf_leaf
  · rw [wf_neg]; wf_leaf

theorem wf_N3 : FWf 21467 N3 := by
  unfold N3
  simp only [fwf_flatMap]
  intro b hb v' hv'
  have hv' := List.mem_range.1 hv'
  have hb : b < 6 := by simp at hb; omega
  have hpre : CWf 21467 (if v' + 1 = 1 then [] else [-e b (v' + 1 - 1)]) := by
    split_ifs
    · simp [cwf_nil]
    · wf_simp; wf_leaf
  wf_simp
  refine ⟨⟨hpre, ?_, ?_⟩, ⟨hpre, ?_, ?_, ?_⟩, hpre, ?_, ?_, ?_⟩ <;> wf_leaf

theorem wf_N4 (no0 : Bool) : FWf 81317 (N4 no0) := by
  unfold N4
  simp only [fwf_append]
  constructor
  · wf_simp
    intro v _ z q _
    have hS : Wf 81317 (S v z q) := wf_S v.isLt z.isLt q.isLt
    refine ⟨⟨⟨hS, ?_⟩, hS, ?_⟩, fun b _ => ⟨⟨?_, ?_, hS⟩, ⟨hS, ?_, ?_⟩, hS, ?_, ?_⟩⟩ <;>
      refine wf_mono ?_ <;> wf_leaf
  · simp only [fwf_flatMap, fwf_append]
    intro v _ z hz b _
    have hz : z.val ≠ v.val := by simpa [Fin.ext_iff] using (List.mem_filter.1 hz).2
    have hqs : CWf 81317 ((V.filter fun q => q ≠ v ∧ q ≠ z).map fun q : Fin 21 => h v z q b) := by
      wf_simp
      intro q hq
      have hq : q.val ≠ v.val ∧ q.val ≠ z.val := by
        simpa [Fin.ext_iff] using (List.mem_filter.1 hq).2
      exact wf_h v.isLt z.isLt q.isLt b.isLt hz hq.1 hq.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · wf_simp
      intro q hq
      have hh : Wf 81317 (h v z q b) := hqs _ (List.mem_map_of_mem hq)
      have hS : Wf 81317 (S v z q) := wf_S v.isLt z.isLt q.isLt
      refine ⟨⟨hh, ?_⟩, ⟨hh, ?_⟩, ⟨hh, hS⟩, hh, ?_, ?_, hS⟩ <;> refine wf_mono ?_ <;> wf_leaf
    · simp only [fwf_map, Prod.forall]
      intro p p' hp
      obtain ⟨h1, h2⟩ := mem_of_mem_pairs hp
      simp only [cwf_cons, cwf_nil, wf_neg, and_true]
      exact ⟨hqs _ h1, hqs _ h2⟩
    · split_ifs
      · simp only [fwf_cons, fwf_nil, cwf_append, cwf_cons, cwf_nil, wf_neg, and_true]
        refine ⟨⟨wf_mono ?_, wf_mono ?_⟩, hqs⟩ <;> wf_leaf
      · simp [fwf_nil]

/-- **Every formula is a well-formed DIMACS formula with `nvars c` variables.** -/
theorem formula_wf (c : Fin 23) {q : ℕ × ℕ × ℕ} (hq : q ∈ subcases c) :
    ∀ C ∈ formula c q, ∀ l ∈ C, l ≠ 0 ∧ l.natAbs ≤ nvars c := by
  change FWf (nvars c) (formula c q)
  have hN : 21467 ≤ nvars c := by unfold nvars; split_ifs <;> norm_num
  obtain ⟨h1, h2, h3⟩ := subcases_lt c q hq
  have hu : FWf 21467 (units q) := by
    unfold units; wf_simp
    refine ⟨?_, ?_, ?_⟩ <;> wf_leaf
  unfold formula base
  simp only [fwf_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨wf_C1.mono hN, wf_C2.mono hN⟩, wf_C3.mono hN⟩, wf_C4.mono hN⟩, wf_C5.mono hN⟩,
    wf_C6.mono hN⟩, wf_C7.mono hN⟩, wf_N1.mono hN⟩, (wf_N2 _).mono hN⟩, wf_N3.mono hN⟩, ?_⟩,
    hu.mono hN⟩
  split_ifs with h
  · simp [fwf_nil]
  · have : nvars c = 81317 := by simp [nvars, h]
    rw [this]; exact wf_N4 _

end K21
