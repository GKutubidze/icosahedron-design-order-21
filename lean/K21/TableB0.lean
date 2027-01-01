import K21.Table

/-!
# The 35,320 admissible blocks B0

For each of them Lean's kernel checks the element of `H` listed in `K21/Witness.lean`.
-/

namespace K21

/-- The number of admissible rings that start with each of the points `8, 9, 11, ..., 20`. -/
def ringCounts : List Nat := [3340, 3340, 2864, 2864, 2864, 2864, 2864, 2864, 2864, 2864, 2864, 2864]

theorem ringCounts_sum : ringCounts.sum = 35320 := by decide

theorem tableB0_0 : chk 131072 (okB0 8) (rings 8) 3340 (witB0.getD 0 0) = true := by
  decide +kernel
theorem tableB0_1 : chk 131072 (okB0 9) (rings 9) 3340 (witB0.getD 1 0) = true := by
  decide +kernel
theorem tableB0_2 : chk 131072 (okB0 11) (rings 11) 2864 (witB0.getD 2 0) = true := by
  decide +kernel
theorem tableB0_3 : chk 131072 (okB0 12) (rings 12) 2864 (witB0.getD 3 0) = true := by
  decide +kernel
theorem tableB0_4 : chk 131072 (okB0 13) (rings 13) 2864 (witB0.getD 4 0) = true := by
  decide +kernel
theorem tableB0_5 : chk 131072 (okB0 14) (rings 14) 2864 (witB0.getD 5 0) = true := by
  decide +kernel
theorem tableB0_6 : chk 131072 (okB0 15) (rings 15) 2864 (witB0.getD 6 0) = true := by
  decide +kernel
theorem tableB0_7 : chk 131072 (okB0 16) (rings 16) 2864 (witB0.getD 7 0) = true := by
  decide +kernel
theorem tableB0_8 : chk 131072 (okB0 17) (rings 17) 2864 (witB0.getD 8 0) = true := by
  decide +kernel
theorem tableB0_9 : chk 131072 (okB0 18) (rings 18) 2864 (witB0.getD 9 0) = true := by
  decide +kernel
theorem tableB0_10 : chk 131072 (okB0 19) (rings 19) 2864 (witB0.getD 10 0) = true := by
  decide +kernel
theorem tableB0_11 : chk 131072 (okB0 20) (rings 20) 2864 (witB0.getD 11 0) = true := by
  decide +kernel

theorem tableB0 (i : Nat) (hi : i < 12) :
    chk 131072 (okB0 (ringPts.getD i 0)) (rings (ringPts.getD i 0)) (ringCounts.getD i 0)
      (witB0.getD i 0) = true :=
  match i with
  | 0 => tableB0_0
  | 1 => tableB0_1
  | 2 => tableB0_2
  | 3 => tableB0_3
  | 4 => tableB0_4
  | 5 => tableB0_5
  | 6 => tableB0_6
  | 7 => tableB0_7
  | 8 => tableB0_8
  | 9 => tableB0_9
  | 10 => tableB0_10
  | 11 => tableB0_11
  | n + 12 => absurd hi (by omega)

/-- **There are 35,320 admissible blocks B0.** -/
theorem rings_count : (ringPts.map fun a => (rings a).length).sum = 35320 := by
  simp only [ringPts, List.map_cons, List.map_nil,
    (chk_sound tableB0_0).1, (chk_sound tableB0_1).1, (chk_sound tableB0_2).1,
    (chk_sound tableB0_3).1, (chk_sound tableB0_4).1, (chk_sound tableB0_5).1,
    (chk_sound tableB0_6).1, (chk_sound tableB0_7).1, (chk_sound tableB0_8).1,
    (chk_sound tableB0_9).1, (chk_sound tableB0_10).1, (chk_sound tableB0_11).1]
  decide

end K21
