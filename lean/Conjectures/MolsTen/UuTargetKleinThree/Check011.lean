import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_10_0 : PLift (cut 0 10 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_10_1 : PLift (rest 0 10 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_10 : Rows 0 10 11 := single (bind c_0_10_0.down c_0_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_15_0 : PLift (cut 0 15 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_15_1 : PLift (cut 0 15 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_15_2 : PLift (rest 0 15 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_15 : Rows 0 15 16 := single (bind c_0_15_0.down (bind c_0_15_1.down c_0_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_48_0 : PLift (cut 0 48 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_48_1 : PLift (cut 0 48 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_48_2 : PLift (rest 0 48 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_48 : Rows 0 48 49 := single (bind c_0_48_0.down (bind c_0_48_1.down c_0_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_2 : PLift (many 1 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_2 : Rows 1 2 3 := block c_1_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_38 : PLift (many 1 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_38 : Rows 1 38 39 := block c_1_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_7_0 : PLift (cut 2 7 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_7_1 : PLift (cut 2 7 12 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_7_2 : PLift (rest 2 7 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_7 : Rows 2 7 8 := single (bind c_2_7_0.down (bind c_2_7_1.down c_2_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_27_0 : PLift (cut 2 27 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_27_1 : PLift (rest 2 27 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_27 : Rows 2 27 28 := single (bind c_2_27_0.down c_2_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_31_0 : PLift (cut 2 31 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_31_1 : PLift (cut 2 31 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_31_2 : PLift (cut 2 31 20 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_31_3 : PLift (rest 2 31 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_31 : Rows 2 31 32 := single (bind c_2_31_0.down (bind c_2_31_1.down (bind c_2_31_2.down c_2_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_96 : PLift (many 2 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_96 : Rows 2 96 97 := block c_2_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_9_0 : PLift (cut 3 9 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_9_1 : PLift (cut 3 9 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_9_2 : PLift (rest 3 9 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_9 : Rows 3 9 10 := single (bind c_3_9_0.down (bind c_3_9_1.down c_3_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_19_0 : PLift (cut 3 19 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_19_1 : PLift (rest 3 19 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_19 : Rows 3 19 20 := single (bind c_3_19_0.down c_3_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_20_0 : PLift (cut 3 20 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_20_1 : PLift (rest 3 20 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_20 : Rows 3 20 21 := single (bind c_3_20_0.down c_3_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_27_0 : PLift (cut 3 27 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_27_1 : PLift (cut 3 27 23 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_27_2 : PLift (rest 3 27 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_27 : Rows 3 27 28 := single (bind c_3_27_0.down (bind c_3_27_1.down c_3_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_36_0 : PLift (cut 3 36 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_36_1 : PLift (rest 3 36 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_36 : Rows 3 36 37 := single (bind c_3_36_0.down c_3_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_49_0 : PLift (cut 3 49 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_49_1 : PLift (rest 3 49 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_49 : Rows 3 49 50 := single (bind c_3_49_0.down c_3_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_56 : PLift (many 3 56 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_56 : Rows 3 56 58 := block c_3_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_2_0 : PLift (cut 4 2 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_2_1 : PLift (rest 4 2 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_2 : Rows 4 2 3 := single (bind c_4_2_0.down c_4_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_12_0 : PLift (cut 4 12 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_12_1 : PLift (rest 4 12 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_12 : Rows 4 12 13 := single (bind c_4_12_0.down c_4_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_8_0 : PLift (cut 5 8 0 45 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_8_1 : PLift (rest 5 8 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_8 : Rows 5 8 9 := single (bind c_5_8_0.down c_5_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_18_0 : PLift (cut 5 18 0 44 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_18_1 : PLift (rest 5 18 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_18 : Rows 5 18 19 := single (bind c_5_18_0.down c_5_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_29_0 : PLift (cut 5 29 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_29_1 : PLift (cut 5 29 29 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_29_2 : PLift (rest 5 29 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_29 : Rows 5 29 30 := single (bind c_5_29_0.down (bind c_5_29_1.down c_5_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_31_0 : PLift (cut 5 31 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_31_1 : PLift (cut 5 31 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_31_2 : PLift (cut 5 31 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_31_3 : PLift (cut 5 31 34 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_31_4 : PLift (rest 5 31 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_31 : Rows 5 31 32 := single (bind c_5_31_0.down (bind c_5_31_1.down (bind c_5_31_2.down (bind c_5_31_3.down c_5_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_45_0 : PLift (cut 5 45 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_45_1 : PLift (rest 5 45 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_45 : Rows 5 45 46 := single (bind c_5_45_0.down c_5_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_53_0 : PLift (cut 5 53 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_53_1 : PLift (cut 5 53 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_53_2 : PLift (rest 5 53 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_53 : Rows 5 53 54 := single (bind c_5_53_0.down (bind c_5_53_1.down c_5_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_55_0 : PLift (cut 5 55 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_55_1 : PLift (cut 5 55 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_55_2 : PLift (rest 5 55 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_55 : Rows 5 55 56 := single (bind c_5_55_0.down (bind c_5_55_1.down c_5_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_94 : PLift (many 5 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_94 : Rows 5 94 95 := block c_5_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_3_0 : PLift (cut 6 3 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_3_1 : PLift (cut 6 3 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_3_2 : PLift (cut 6 3 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_3_3 : PLift (rest 6 3 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_3 : Rows 6 3 4 := single (bind c_6_3_0.down (bind c_6_3_1.down (bind c_6_3_2.down c_6_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_30_0 : PLift (cut 6 30 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_30_1 : PLift (cut 6 30 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_30_2 : PLift (cut 6 30 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_30_3 : PLift (cut 6 30 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_30_4 : PLift (rest 6 30 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_30 : Rows 6 30 31 := single (bind c_6_30_0.down (bind c_6_30_1.down (bind c_6_30_2.down (bind c_6_30_3.down c_6_30_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_16_0 : PLift (cut 7 16 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_16_1 : PLift (cut 7 16 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_16_2 : PLift (cut 7 16 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_16_3 : PLift (cut 7 16 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_16_4 : PLift (rest 7 16 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_16 : Rows 7 16 17 := single (bind c_7_16_0.down (bind c_7_16_1.down (bind c_7_16_2.down (bind c_7_16_3.down c_7_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_37_0 : PLift (cut 7 37 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_37_1 : PLift (cut 7 37 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_37_2 : PLift (cut 7 37 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_37_3 : PLift (rest 7 37 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_37 : Rows 7 37 38 := single (bind c_7_37_0.down (bind c_7_37_1.down (bind c_7_37_2.down c_7_37_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_39_0 : PLift (cut 7 39 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_39_1 : PLift (cut 7 39 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_39_2 : PLift (cut 7 39 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_39_3 : PLift (cut 7 39 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_39_4 : PLift (cut 7 39 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_39_5 : PLift (cut 7 39 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_39_6 : PLift (rest 7 39 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_39 : Rows 7 39 40 := single (bind c_7_39_0.down (bind c_7_39_1.down (bind c_7_39_2.down (bind c_7_39_3.down (bind c_7_39_4.down (bind c_7_39_5.down c_7_39_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_41 : PLift (many 7 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_41 : Rows 7 41 42 := block c_7_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_43_0 : PLift (cut 7 43 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_43_1 : PLift (rest 7 43 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_43 : Rows 7 43 44 := single (bind c_7_43_0.down c_7_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_46 : PLift (many 7 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_46 : Rows 7 46 47 := block c_7_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_61_0 : PLift (cut 7 61 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_61_1 : PLift (cut 7 61 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_61_2 : PLift (cut 7 61 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_61_3 : PLift (cut 7 61 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_61_4 : PLift (rest 7 61 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_61 : Rows 7 61 62 := single (bind c_7_61_0.down (bind c_7_61_1.down (bind c_7_61_2.down (bind c_7_61_3.down c_7_61_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_87 : PLift (many 7 87 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_87 : Rows 7 87 88 := block c_7_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_95_0 : PLift (cut 7 95 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_95_1 : PLift (rest 7 95 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_95 : Rows 7 95 96 := single (bind c_7_95_0.down c_7_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_98_0 : PLift (cut 7 98 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_98_1 : PLift (cut 7 98 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_98_2 : PLift (rest 7 98 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_98 : Rows 7 98 99 := single (bind c_7_98_0.down (bind c_7_98_1.down c_7_98_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_12 : PLift (many 8 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_12 : Rows 8 12 13 := block c_8_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_20_0 : PLift (cut 8 20 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_20_1 : PLift (rest 8 20 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_20 : Rows 8 20 21 := single (bind c_8_20_0.down c_8_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_0 : PLift (cut 8 27 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_1 : PLift (cut 8 27 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_2 : PLift (cut 8 27 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_3 : PLift (cut 8 27 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_4 : PLift (cut 8 27 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_5 : PLift (cut 8 27 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_6 : PLift (cut 8 27 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_7 : PLift (cut 8 27 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_8 : PLift (cut 8 27 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_9 : PLift (cut 8 27 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_10 : PLift (cut 8 27 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_27_11 : PLift (rest 8 27 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_27 : Rows 8 27 28 := single (bind c_8_27_0.down (bind c_8_27_1.down (bind c_8_27_2.down (bind c_8_27_3.down (bind c_8_27_4.down (bind c_8_27_5.down (bind c_8_27_6.down (bind c_8_27_7.down (bind c_8_27_8.down (bind c_8_27_9.down (bind c_8_27_10.down c_8_27_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_36_0 : PLift (cut 8 36 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_36_1 : PLift (rest 8 36 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_36 : Rows 8 36 37 := single (bind c_8_36_0.down c_8_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_54_0 : PLift (cut 8 54 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_54_1 : PLift (cut 8 54 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_54_2 : PLift (cut 8 54 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_54_3 : PLift (cut 8 54 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_54_4 : PLift (rest 8 54 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_54 : Rows 8 54 55 := single (bind c_8_54_0.down (bind c_8_54_1.down (bind c_8_54_2.down (bind c_8_54_3.down c_8_54_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_82 : PLift (many 8 82 13 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_82 : Rows 8 82 95 := block c_8_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_7_0 : PLift (cut 9 7 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_7_1 : PLift (cut 9 7 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_7_2 : PLift (cut 9 7 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_7_3 : PLift (rest 9 7 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_7 : Rows 9 7 8 := single (bind c_9_7_0.down (bind c_9_7_1.down (bind c_9_7_2.down c_9_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_17_0 : PLift (cut 9 17 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_17_1 : PLift (cut 9 17 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_17_2 : PLift (rest 9 17 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_17 : Rows 9 17 18 := single (bind c_9_17_0.down (bind c_9_17_1.down c_9_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_32_0 : PLift (cut 9 32 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_32_1 : PLift (cut 9 32 8 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_32_2 : PLift (cut 9 32 21 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_32_3 : PLift (rest 9 32 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_32 : Rows 9 32 33 := single (bind c_9_32_0.down (bind c_9_32_1.down (bind c_9_32_2.down c_9_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_44 : PLift (many 9 44 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_44 : Rows 9 44 46 := block c_9_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_59 : PLift (many 9 59 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_59 : Rows 9 59 60 := block c_9_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_9_0 : PLift (cut 10 9 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_9_1 : PLift (rest 10 9 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_9 : Rows 10 9 10 := single (bind c_10_9_0.down c_10_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_55 : PLift (many 10 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_55 : Rows 10 55 56 := block c_10_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_56 : PLift (many 10 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_56 : Rows 10 56 57 := block c_10_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_57_0 : PLift (cut 10 57 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_57_1 : PLift (rest 10 57 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_57 : Rows 10 57 58 := single (bind c_10_57_0.down c_10_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_79 : PLift (many 10 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_79 : Rows 10 79 81 := block c_10_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_96_0 : PLift (cut 10 96 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_96_1 : PLift (rest 10 96 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_96 : Rows 10 96 97 := single (bind c_10_96_0.down c_10_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_0_0 : PLift (cut 11 0 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_0_1 : PLift (cut 11 0 15 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_0_2 : PLift (rest 11 0 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_0 : Rows 11 0 1 := single (bind c_11_0_0.down (bind c_11_0_1.down c_11_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_16_0 : PLift (cut 11 16 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_16_1 : PLift (rest 11 16 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_16 : Rows 11 16 17 := single (bind c_11_16_0.down c_11_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_32 : PLift (many 11 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_32 : Rows 11 32 33 := block c_11_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_36_0 : PLift (cut 11 36 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_36_1 : PLift (rest 11 36 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_36 : Rows 11 36 37 := single (bind c_11_36_0.down c_11_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_48 : PLift (many 11 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_48 : Rows 11 48 49 := block c_11_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_56 : PLift (many 11 56 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_56 : Rows 11 56 59 := block c_11_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_80 : PLift (many 11 80 60 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_80 : Rows 11 80 140 := block c_11_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_7_0 : PLift (cut 12 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_7_1 : PLift (cut 12 7 5 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_7_2 : PLift (rest 12 7 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_7 : Rows 12 7 8 := single (bind c_12_7_0.down (bind c_12_7_1.down c_12_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_11 : PLift (many 12 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_11 : Rows 12 11 12 := block c_12_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_51_0 : PLift (cut 12 51 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_51_1 : PLift (rest 12 51 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_51 : Rows 12 51 52 := single (bind c_12_51_0.down c_12_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_53_0 : PLift (cut 12 53 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_53_1 : PLift (rest 12 53 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_53 : Rows 12 53 54 := single (bind c_12_53_0.down c_12_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_61_0 : PLift (cut 12 61 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_61_1 : PLift (cut 12 61 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_61_2 : PLift (cut 12 61 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_61_3 : PLift (rest 12 61 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_61 : Rows 12 61 62 := single (bind c_12_61_0.down (bind c_12_61_1.down (bind c_12_61_2.down c_12_61_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_65 : PLift (many 12 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_65 : Rows 12 65 66 := block c_12_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_71 : PLift (many 12 71 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_71 : Rows 12 71 72 := block c_12_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_77_0 : PLift (cut 12 77 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_77_1 : PLift (rest 12 77 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_77 : Rows 12 77 78 := single (bind c_12_77_0.down c_12_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_3_0 : PLift (cut 13 3 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_3_1 : PLift (cut 13 3 8 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_3_2 : PLift (cut 13 3 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_3_3 : PLift (cut 13 3 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_3_4 : PLift (rest 13 3 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_3 : Rows 13 3 4 := single (bind c_13_3_0.down (bind c_13_3_1.down (bind c_13_3_2.down (bind c_13_3_3.down c_13_3_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_29 : PLift (many 13 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_29 : Rows 13 29 30 := block c_13_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_49_0 : PLift (cut 13 49 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_49_1 : PLift (cut 13 49 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_49_2 : PLift (cut 13 49 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_49_3 : PLift (cut 13 49 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_49_4 : PLift (cut 13 49 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_49_5 : PLift (rest 13 49 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_49 : Rows 13 49 50 := single (bind c_13_49_0.down (bind c_13_49_1.down (bind c_13_49_2.down (bind c_13_49_3.down (bind c_13_49_4.down c_13_49_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_57 : PLift (many 13 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_57 : Rows 13 57 58 := block c_13_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_0 : PLift (cut 13 63 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_1 : PLift (cut 13 63 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_2 : PLift (cut 13 63 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_3 : PLift (cut 13 63 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_4 : PLift (cut 13 63 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_5 : PLift (cut 13 63 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_6 : PLift (cut 13 63 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_63_7 : PLift (rest 13 63 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_63 : Rows 13 63 64 := single (bind c_13_63_0.down (bind c_13_63_1.down (bind c_13_63_2.down (bind c_13_63_3.down (bind c_13_63_4.down (bind c_13_63_5.down (bind c_13_63_6.down c_13_63_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_71 : PLift (many 13 71 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_71 : Rows 13 71 73 := block c_13_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_77 : PLift (many 13 77 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_77 : Rows 13 77 79 := block c_13_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_87_0 : PLift (cut 13 87 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_87_1 : PLift (cut 13 87 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_87_2 : PLift (rest 13 87 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_87 : Rows 13 87 88 := single (bind c_13_87_0.down (bind c_13_87_1.down c_13_87_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_88 : PLift (many 13 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_88 : Rows 13 88 89 := block c_13_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_92 : PLift (many 13 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_92 : Rows 13 92 93 := block c_13_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_101_0 : PLift (cut 13 101 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_101_1 : PLift (rest 13 101 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_101 : Rows 13 101 102 := single (bind c_13_101_0.down c_13_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_10 : PLift (many 14 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_10 : Rows 14 10 11 := block c_14_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_24_0 : PLift (cut 14 24 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_24_1 : PLift (cut 14 24 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_24_2 : PLift (cut 14 24 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_24_3 : PLift (cut 14 24 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_24_4 : PLift (cut 14 24 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_24_5 : PLift (rest 14 24 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_24 : Rows 14 24 25 := single (bind c_14_24_0.down (bind c_14_24_1.down (bind c_14_24_2.down (bind c_14_24_3.down (bind c_14_24_4.down c_14_24_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_26 : PLift (many 14 26 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_26 : Rows 14 26 27 := block c_14_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_41_0 : PLift (cut 14 41 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_41_1 : PLift (cut 14 41 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_41_2 : PLift (cut 14 41 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_41_3 : PLift (cut 14 41 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_41_4 : PLift (rest 14 41 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_41 : Rows 14 41 42 := single (bind c_14_41_0.down (bind c_14_41_1.down (bind c_14_41_2.down (bind c_14_41_3.down c_14_41_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_0_0 : PLift (cut 15 0 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_0_1 : PLift (cut 15 0 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_0_2 : PLift (cut 15 0 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_0_3 : PLift (cut 15 0 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_0_4 : PLift (cut 15 0 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_0_5 : PLift (cut 15 0 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_0_6 : PLift (rest 15 0 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_0 : Rows 15 0 1 := single (bind c_15_0_0.down (bind c_15_0_1.down (bind c_15_0_2.down (bind c_15_0_3.down (bind c_15_0_4.down (bind c_15_0_5.down c_15_0_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_5 : PLift (many 15 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_5 : Rows 15 5 6 := block c_15_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_43 : PLift (many 15 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_43 : Rows 15 43 44 := block c_15_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_53 : PLift (many 15 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_53 : Rows 15 53 54 := block c_15_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_63 : PLift (many 15 63 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_63 : Rows 15 63 65 := block c_15_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_2_0 : PLift (cut 16 2 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_2_1 : PLift (cut 16 2 1 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_2_2 : PLift (cut 16 2 5 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_2_3 : PLift (cut 16 2 15 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_2_4 : PLift (cut 16 2 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_2_5 : PLift (rest 16 2 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_2 : Rows 16 2 3 := single (bind c_16_2_0.down (bind c_16_2_1.down (bind c_16_2_2.down (bind c_16_2_3.down (bind c_16_2_4.down c_16_2_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_16_0 : PLift (cut 16 16 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_16_1 : PLift (cut 16 16 16 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_16_2 : PLift (cut 16 16 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_16_3 : PLift (rest 16 16 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_16 : Rows 16 16 17 := single (bind c_16_16_0.down (bind c_16_16_1.down (bind c_16_16_2.down c_16_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_20_0 : PLift (cut 16 20 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_20_1 : PLift (cut 16 20 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_20_2 : PLift (cut 16 20 18 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_20_3 : PLift (rest 16 20 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_20 : Rows 16 20 21 := single (bind c_16_20_0.down (bind c_16_20_1.down (bind c_16_20_2.down c_16_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_23_0 : PLift (cut 16 23 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_23_1 : PLift (rest 16 23 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_23 : Rows 16 23 24 := single (bind c_16_23_0.down c_16_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_32_0 : PLift (cut 16 32 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_32_1 : PLift (cut 16 32 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_32_2 : PLift (cut 16 32 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_32_3 : PLift (rest 16 32 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_32 : Rows 16 32 33 := single (bind c_16_32_0.down (bind c_16_32_1.down (bind c_16_32_2.down c_16_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_70 : PLift (many 16 70 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_70 : Rows 16 70 73 := block c_16_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_75 : PLift (many 16 75 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_75 : Rows 16 75 77 := block c_16_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_101 : PLift (many 16 101 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_101 : Rows 16 101 103 := block c_16_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_1_0 : PLift (cut 17 1 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_1_1 : PLift (rest 17 1 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_1 : Rows 17 1 2 := single (bind c_17_1_0.down c_17_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_6 : PLift (many 17 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_6 : Rows 17 6 7 := block c_17_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_35_0 : PLift (cut 17 35 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_35_1 : PLift (cut 17 35 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_35_2 : PLift (cut 17 35 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_35_3 : PLift (cut 17 35 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_35_4 : PLift (rest 17 35 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_35 : Rows 17 35 36 := single (bind c_17_35_0.down (bind c_17_35_1.down (bind c_17_35_2.down (bind c_17_35_3.down c_17_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_39_0 : PLift (cut 17 39 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_39_1 : PLift (rest 17 39 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_39 : Rows 17 39 40 := single (bind c_17_39_0.down c_17_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_0 : PLift (cut 17 48 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_1 : PLift (cut 17 48 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_2 : PLift (cut 17 48 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_3 : PLift (cut 17 48 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_4 : PLift (cut 17 48 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_5 : PLift (cut 17 48 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_6 : PLift (cut 17 48 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_7 : PLift (cut 17 48 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_8 : PLift (cut 17 48 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_9 : PLift (cut 17 48 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_10 : PLift (cut 17 48 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_48_11 : PLift (rest 17 48 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_48 : Rows 17 48 49 := single (bind c_17_48_0.down (bind c_17_48_1.down (bind c_17_48_2.down (bind c_17_48_3.down (bind c_17_48_4.down (bind c_17_48_5.down (bind c_17_48_6.down (bind c_17_48_7.down (bind c_17_48_8.down (bind c_17_48_9.down (bind c_17_48_10.down c_17_48_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_84 : PLift (many 17 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_84 : Rows 17 84 85 := block c_17_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_97_0 : PLift (cut 17 97 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_97_1 : PLift (rest 17 97 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_97 : Rows 17 97 98 := single (bind c_17_97_0.down c_17_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_31_0 : PLift (cut 18 31 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_31_1 : PLift (rest 18 31 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_31 : Rows 18 31 32 := single (bind c_18_31_0.down c_18_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_35_0 : PLift (cut 18 35 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_35_1 : PLift (cut 18 35 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_35_2 : PLift (rest 18 35 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_35 : Rows 18 35 36 := single (bind c_18_35_0.down (bind c_18_35_1.down c_18_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_44 : PLift (many 18 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_44 : Rows 18 44 45 := block c_18_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_8_0 : PLift (cut 19 8 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_8_1 : PLift (rest 19 8 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_8 : Rows 19 8 9 := single (bind c_19_8_0.down c_19_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_14 : PLift (many 19 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_14 : Rows 19 14 15 := block c_19_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_0 : PLift (cut 19 30 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_1 : PLift (cut 19 30 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_2 : PLift (cut 19 30 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_3 : PLift (cut 19 30 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_4 : PLift (cut 19 30 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_5 : PLift (cut 19 30 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_6 : PLift (cut 19 30 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_30_7 : PLift (rest 19 30 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_30 : Rows 19 30 31 := single (bind c_19_30_0.down (bind c_19_30_1.down (bind c_19_30_2.down (bind c_19_30_3.down (bind c_19_30_4.down (bind c_19_30_5.down (bind c_19_30_6.down c_19_30_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_42_0 : PLift (cut 19 42 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_42_1 : PLift (rest 19 42 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_42 : Rows 19 42 43 := single (bind c_19_42_0.down c_19_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_45 : PLift (many 19 45 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_45 : Rows 19 45 53 := block c_19_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_76 : PLift (many 19 76 11 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_76 : Rows 19 76 87 := block c_19_76.down

end KThree.SupportBatch3
