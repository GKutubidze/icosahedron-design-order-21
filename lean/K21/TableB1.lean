import K21.Table

/-!
# The 21,412 apex triples in B1

For each of them Lean's kernel checks the element of `H` listed in `K21/Witness.lean`: it fixes the
block B0 of the cube and moves one of the 8,590 listed subcases to the triple.
-/

namespace K21

/-- The number of admissible apex triples of each cube. -/
def apexCounts : List Nat :=
  [509, 484, 507, 531, 531, 810, 836, 814, 836, 818, 840, 832, 836, 840, 818, 840, 1390, 1390, 1390, 1390, 1390, 1390, 1390]

theorem apexCounts_sum : apexCounts.sum = 21412 := by decide

/-- There are 8,590 subcases. -/
theorem subcases_count : ((List.finRange 23).map fun c => (subcases c).length).sum = 8590 := by
  decide +kernel

/-- The packed lists are the lists in `K21/Data.lean`. -/
theorem entry_subPack : ∀ c : Fin 23,
    (List.range (subcases c).length).map (entry (subPack.getD c.val 0)) = subcases c := by
  decide +kernel

/-- The statement checked for cube `c`. -/
abbrev CheckB1 (c : Fin 23) : Prop :=
  chk 8388608 (okB1 (pack (rep c)) (subPack.getD c.val 0) (subcases c).length)
    (apexes (badMask (rep c))) (apexCounts.getD c.val 0) (witB1.getD c.val 0) = true

theorem tableB1_0 : CheckB1 0 := by decide +kernel
theorem tableB1_1 : CheckB1 1 := by decide +kernel
theorem tableB1_2 : CheckB1 2 := by decide +kernel
theorem tableB1_3 : CheckB1 3 := by decide +kernel
theorem tableB1_4 : CheckB1 4 := by decide +kernel
theorem tableB1_5 : CheckB1 5 := by decide +kernel
theorem tableB1_6 : CheckB1 6 := by decide +kernel
theorem tableB1_7 : CheckB1 7 := by decide +kernel
theorem tableB1_8 : CheckB1 8 := by decide +kernel
theorem tableB1_9 : CheckB1 9 := by decide +kernel
theorem tableB1_10 : CheckB1 10 := by decide +kernel
theorem tableB1_11 : CheckB1 11 := by decide +kernel
theorem tableB1_12 : CheckB1 12 := by decide +kernel
theorem tableB1_13 : CheckB1 13 := by decide +kernel
theorem tableB1_14 : CheckB1 14 := by decide +kernel
theorem tableB1_15 : CheckB1 15 := by decide +kernel
theorem tableB1_16 : CheckB1 16 := by decide +kernel
theorem tableB1_17 : CheckB1 17 := by decide +kernel
theorem tableB1_18 : CheckB1 18 := by decide +kernel
theorem tableB1_19 : CheckB1 19 := by decide +kernel
theorem tableB1_20 : CheckB1 20 := by decide +kernel
theorem tableB1_21 : CheckB1 21 := by decide +kernel
theorem tableB1_22 : CheckB1 22 := by decide +kernel

theorem tableB1 (c : Fin 23) : CheckB1 c :=
  match c with
  | ⟨0, _⟩ => tableB1_0
  | ⟨1, _⟩ => tableB1_1
  | ⟨2, _⟩ => tableB1_2
  | ⟨3, _⟩ => tableB1_3
  | ⟨4, _⟩ => tableB1_4
  | ⟨5, _⟩ => tableB1_5
  | ⟨6, _⟩ => tableB1_6
  | ⟨7, _⟩ => tableB1_7
  | ⟨8, _⟩ => tableB1_8
  | ⟨9, _⟩ => tableB1_9
  | ⟨10, _⟩ => tableB1_10
  | ⟨11, _⟩ => tableB1_11
  | ⟨12, _⟩ => tableB1_12
  | ⟨13, _⟩ => tableB1_13
  | ⟨14, _⟩ => tableB1_14
  | ⟨15, _⟩ => tableB1_15
  | ⟨16, _⟩ => tableB1_16
  | ⟨17, _⟩ => tableB1_17
  | ⟨18, _⟩ => tableB1_18
  | ⟨19, _⟩ => tableB1_19
  | ⟨20, _⟩ => tableB1_20
  | ⟨21, _⟩ => tableB1_21
  | ⟨22, _⟩ => tableB1_22
  | ⟨n + 23, h⟩ => absurd h (by omega)

/-- **There are 21,412 admissible apex triples.** -/
theorem apexes_count :
    ((List.finRange 23).map fun c => (apexes (badMask (rep c))).length).sum = 21412 := by
  have h : ((List.finRange 23).map fun c => (apexes (badMask (rep c))).length)
      = (List.finRange 23).map fun c => apexCounts.getD c.val 0 :=
    List.map_congr_left fun c _ => (chk_sound (tableB1 c)).1
  rw [h]; decide

end K21
