import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_16_0 : PLift (cut 20 16 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_16_1 : PLift (rest 20 16 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_16 : Rows 20 16 17 := single (bind c_20_16_0.down c_20_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_29 : PLift (many 20 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_29 : Rows 20 29 30 := block c_20_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_58_0 : PLift (cut 20 58 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_58_1 : PLift (cut 20 58 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_58_2 : PLift (cut 20 58 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_58_3 : PLift (rest 20 58 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_58 : Rows 20 58 59 := single (bind c_20_58_0.down (bind c_20_58_1.down (bind c_20_58_2.down c_20_58_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_61_0 : PLift (cut 20 61 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_61_1 : PLift (cut 20 61 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_61_2 : PLift (rest 20 61 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_61 : Rows 20 61 62 := single (bind c_20_61_0.down (bind c_20_61_1.down c_20_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_24_0 : PLift (cut 21 24 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_24_1 : PLift (rest 21 24 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_24 : Rows 21 24 25 := single (bind c_21_24_0.down c_21_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_32_0 : PLift (cut 21 32 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_32_1 : PLift (cut 21 32 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_32_2 : PLift (cut 21 32 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_32_3 : PLift (cut 21 32 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_32_4 : PLift (rest 21 32 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_32 : Rows 21 32 33 := single (bind c_21_32_0.down (bind c_21_32_1.down (bind c_21_32_2.down (bind c_21_32_3.down c_21_32_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_48_0 : PLift (cut 21 48 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_48_1 : PLift (rest 21 48 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_48 : Rows 21 48 49 := single (bind c_21_48_0.down c_21_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_33 : PLift (many 22 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_33 : Rows 22 33 34 := block c_22_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_69 : PLift (many 22 69 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_69 : Rows 22 69 73 := block c_22_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_4_0 : PLift (cut 23 4 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_4_1 : PLift (cut 23 4 14 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_4_2 : PLift (rest 23 4 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_4 : Rows 23 4 5 := single (bind c_23_4_0.down (bind c_23_4_1.down c_23_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_6_0 : PLift (cut 23 6 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_6_1 : PLift (cut 23 6 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_6_2 : PLift (cut 23 6 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_6_3 : PLift (cut 23 6 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_6_4 : PLift (rest 23 6 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_6 : Rows 23 6 7 := single (bind c_23_6_0.down (bind c_23_6_1.down (bind c_23_6_2.down (bind c_23_6_3.down c_23_6_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_22_0 : PLift (cut 23 22 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_22_1 : PLift (cut 23 22 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_22_2 : PLift (rest 23 22 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_22 : Rows 23 22 23 := single (bind c_23_22_0.down (bind c_23_22_1.down c_23_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_30_0 : PLift (cut 23 30 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_30_1 : PLift (cut 23 30 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_30_2 : PLift (cut 23 30 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_30_3 : PLift (rest 23 30 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_30 : Rows 23 30 31 := single (bind c_23_30_0.down (bind c_23_30_1.down (bind c_23_30_2.down c_23_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_34_0 : PLift (cut 23 34 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_34_1 : PLift (cut 23 34 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_34_2 : PLift (rest 23 34 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_34 : Rows 23 34 35 := single (bind c_23_34_0.down (bind c_23_34_1.down c_23_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_48 : PLift (many 23 48 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_48 : Rows 23 48 50 := block c_23_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_54_0 : PLift (cut 23 54 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_54_1 : PLift (rest 23 54 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_54 : Rows 23 54 55 := single (bind c_23_54_0.down c_23_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_14_0 : PLift (cut 24 14 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_14_1 : PLift (cut 24 14 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_14_2 : PLift (cut 24 14 17 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_14_3 : PLift (rest 24 14 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_14 : Rows 24 14 15 := single (bind c_24_14_0.down (bind c_24_14_1.down (bind c_24_14_2.down c_24_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_19_0 : PLift (cut 24 19 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_19_1 : PLift (cut 24 19 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_19_2 : PLift (cut 24 19 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_19_3 : PLift (rest 24 19 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_19 : Rows 24 19 20 := single (bind c_24_19_0.down (bind c_24_19_1.down (bind c_24_19_2.down c_24_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_22_0 : PLift (cut 24 22 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_22_1 : PLift (cut 24 22 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_22_2 : PLift (cut 24 22 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_22_3 : PLift (cut 24 22 30 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_22_4 : PLift (rest 24 22 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_22 : Rows 24 22 23 := single (bind c_24_22_0.down (bind c_24_22_1.down (bind c_24_22_2.down (bind c_24_22_3.down c_24_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_40 : PLift (many 24 40 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_40 : Rows 24 40 45 := block c_24_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_60 : PLift (many 24 60 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_60 : Rows 24 60 61 := block c_24_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_10_0 : PLift (cut 25 10 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_10_1 : PLift (cut 25 10 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_10_2 : PLift (rest 25 10 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_10 : Rows 25 10 11 := single (bind c_25_10_0.down (bind c_25_10_1.down c_25_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_20_0 : PLift (cut 25 20 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_20_1 : PLift (cut 25 20 20 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_20_2 : PLift (rest 25 20 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_20 : Rows 25 20 21 := single (bind c_25_20_0.down (bind c_25_20_1.down c_25_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_41_0 : PLift (cut 25 41 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_41_1 : PLift (rest 25 41 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_41 : Rows 25 41 42 := single (bind c_25_41_0.down c_25_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_47 : PLift (many 25 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_47 : Rows 25 47 48 := block c_25_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_62_0 : PLift (cut 25 62 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_62_1 : PLift (cut 25 62 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_62_2 : PLift (rest 25 62 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_62 : Rows 25 62 63 := single (bind c_25_62_0.down (bind c_25_62_1.down c_25_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_65_0 : PLift (cut 25 65 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_65_1 : PLift (rest 25 65 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_65 : Rows 25 65 66 := single (bind c_25_65_0.down c_25_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_70_0 : PLift (cut 25 70 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_70_1 : PLift (rest 25 70 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_70 : Rows 25 70 71 := single (bind c_25_70_0.down c_25_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_86 : PLift (many 25 86 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_86 : Rows 25 86 88 := block c_25_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_7_0 : PLift (cut 26 7 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_7_1 : PLift (cut 26 7 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_7_2 : PLift (cut 26 7 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_7_3 : PLift (rest 26 7 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_7 : Rows 26 7 8 := single (bind c_26_7_0.down (bind c_26_7_1.down (bind c_26_7_2.down c_26_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_8_0 : PLift (cut 26 8 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_8_1 : PLift (rest 26 8 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_8 : Rows 26 8 9 := single (bind c_26_8_0.down c_26_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_37_0 : PLift (cut 26 37 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_37_1 : PLift (cut 26 37 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_37_2 : PLift (cut 26 37 21 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_37_3 : PLift (cut 26 37 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_37_4 : PLift (cut 26 37 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_37_5 : PLift (cut 26 37 34 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_37_6 : PLift (rest 26 37 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_37 : Rows 26 37 38 := single (bind c_26_37_0.down (bind c_26_37_1.down (bind c_26_37_2.down (bind c_26_37_3.down (bind c_26_37_4.down (bind c_26_37_5.down c_26_37_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_46_0 : PLift (cut 26 46 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_46_1 : PLift (cut 26 46 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_46_2 : PLift (rest 26 46 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_46 : Rows 26 46 47 := single (bind c_26_46_0.down (bind c_26_46_1.down c_26_46_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_48 : PLift (many 26 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_48 : Rows 26 48 49 := block c_26_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_53_0 : PLift (cut 26 53 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_53_1 : PLift (rest 26 53 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_53 : Rows 26 53 54 := single (bind c_26_53_0.down c_26_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_67_0 : PLift (cut 26 67 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_67_1 : PLift (cut 26 67 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_67_2 : PLift (cut 26 67 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_67_3 : PLift (rest 26 67 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_67 : Rows 26 67 68 := single (bind c_26_67_0.down (bind c_26_67_1.down (bind c_26_67_2.down c_26_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_72_0 : PLift (cut 26 72 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_72_1 : PLift (cut 26 72 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_72_2 : PLift (cut 26 72 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_72_3 : PLift (cut 26 72 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_72_4 : PLift (rest 26 72 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_72 : Rows 26 72 73 := single (bind c_26_72_0.down (bind c_26_72_1.down (bind c_26_72_2.down (bind c_26_72_3.down c_26_72_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_75 : PLift (many 26 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_75 : Rows 26 75 76 := block c_26_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_96 : PLift (many 26 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_96 : Rows 26 96 97 := block c_26_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_97 : PLift (many 26 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_97 : Rows 26 97 98 := block c_26_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_22_0 : PLift (cut 27 22 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_22_1 : PLift (cut 27 22 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_22_2 : PLift (cut 27 22 19 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_22_3 : PLift (cut 27 22 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_22_4 : PLift (cut 27 22 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_22_5 : PLift (rest 27 22 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_22 : Rows 27 22 23 := single (bind c_27_22_0.down (bind c_27_22_1.down (bind c_27_22_2.down (bind c_27_22_3.down (bind c_27_22_4.down c_27_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_33_0 : PLift (cut 27 33 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_33_1 : PLift (cut 27 33 32 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_33_2 : PLift (rest 27 33 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_33 : Rows 27 33 34 := single (bind c_27_33_0.down (bind c_27_33_1.down c_27_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_34_0 : PLift (cut 27 34 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_34_1 : PLift (cut 27 34 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_34_2 : PLift (cut 27 34 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_34_3 : PLift (cut 27 34 21 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_34_4 : PLift (rest 27 34 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_34 : Rows 27 34 35 := single (bind c_27_34_0.down (bind c_27_34_1.down (bind c_27_34_2.down (bind c_27_34_3.down c_27_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_67_0 : PLift (cut 27 67 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_67_1 : PLift (cut 27 67 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_67_2 : PLift (rest 27 67 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_67 : Rows 27 67 68 := single (bind c_27_67_0.down (bind c_27_67_1.down c_27_67_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_81 : PLift (many 27 81 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_81 : Rows 27 81 84 := block c_27_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_87 : PLift (many 27 87 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_87 : Rows 27 87 88 := block c_27_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_106_0 : PLift (rest 27 106 0 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_106 : Rows 27 106 107 := single c_27_106_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_10_0 : PLift (cut 28 10 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_10_1 : PLift (cut 28 10 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_10_2 : PLift (cut 28 10 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_10_3 : PLift (cut 28 10 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_10_4 : PLift (cut 28 10 30 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_10_5 : PLift (rest 28 10 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_10 : Rows 28 10 11 := single (bind c_28_10_0.down (bind c_28_10_1.down (bind c_28_10_2.down (bind c_28_10_3.down (bind c_28_10_4.down c_28_10_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_11_0 : PLift (cut 28 11 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_11_1 : PLift (rest 28 11 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_11 : Rows 28 11 12 := single (bind c_28_11_0.down c_28_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_15_0 : PLift (cut 28 15 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_15_1 : PLift (cut 28 15 14 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_15_2 : PLift (rest 28 15 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_15 : Rows 28 15 16 := single (bind c_28_15_0.down (bind c_28_15_1.down c_28_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_23_0 : PLift (cut 28 23 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_23_1 : PLift (cut 28 23 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_23_2 : PLift (rest 28 23 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_23 : Rows 28 23 24 := single (bind c_28_23_0.down (bind c_28_23_1.down c_28_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_24_0 : PLift (cut 28 24 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_24_1 : PLift (cut 28 24 28 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_24_2 : PLift (rest 28 24 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_24 : Rows 28 24 25 := single (bind c_28_24_0.down (bind c_28_24_1.down c_28_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_0 : PLift (cut 28 52 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_1 : PLift (cut 28 52 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_2 : PLift (cut 28 52 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_3 : PLift (cut 28 52 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_4 : PLift (cut 28 52 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_5 : PLift (cut 28 52 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_6 : PLift (cut 28 52 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_52_7 : PLift (rest 28 52 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_52 : Rows 28 52 53 := single (bind c_28_52_0.down (bind c_28_52_1.down (bind c_28_52_2.down (bind c_28_52_3.down (bind c_28_52_4.down (bind c_28_52_5.down (bind c_28_52_6.down c_28_52_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_62_0 : PLift (cut 28 62 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_62_1 : PLift (rest 28 62 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_62 : Rows 28 62 63 := single (bind c_28_62_0.down c_28_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_65_0 : PLift (cut 28 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_65_1 : PLift (cut 28 65 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_65_2 : PLift (cut 28 65 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_65_3 : PLift (cut 28 65 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_65_4 : PLift (rest 28 65 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_65 : Rows 28 65 66 := single (bind c_28_65_0.down (bind c_28_65_1.down (bind c_28_65_2.down (bind c_28_65_3.down c_28_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_88 : PLift (many 28 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_88 : Rows 28 88 90 := block c_28_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_0_0 : PLift (cut 29 0 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_0_1 : PLift (cut 29 0 11 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_0_2 : PLift (cut 29 0 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_0_3 : PLift (cut 29 0 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_0_4 : PLift (rest 29 0 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_0 : Rows 29 0 1 := single (bind c_29_0_0.down (bind c_29_0_1.down (bind c_29_0_2.down (bind c_29_0_3.down c_29_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_16_0 : PLift (cut 29 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_16_1 : PLift (cut 29 16 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_16_2 : PLift (cut 29 16 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_16_3 : PLift (cut 29 16 28 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_16_4 : PLift (cut 29 16 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_16_5 : PLift (rest 29 16 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_16 : Rows 29 16 17 := single (bind c_29_16_0.down (bind c_29_16_1.down (bind c_29_16_2.down (bind c_29_16_3.down (bind c_29_16_4.down c_29_16_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_19_0 : PLift (cut 29 19 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_19_1 : PLift (cut 29 19 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_19_2 : PLift (cut 29 19 29 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_19_3 : PLift (rest 29 19 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_19 : Rows 29 19 20 := single (bind c_29_19_0.down (bind c_29_19_1.down (bind c_29_19_2.down c_29_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_24_0 : PLift (cut 29 24 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_24_1 : PLift (cut 29 24 29 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_24_2 : PLift (rest 29 24 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_24 : Rows 29 24 25 := single (bind c_29_24_0.down (bind c_29_24_1.down c_29_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_43_0 : PLift (cut 29 43 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_43_1 : PLift (rest 29 43 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_43 : Rows 29 43 44 := single (bind c_29_43_0.down c_29_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_52_0 : PLift (cut 29 52 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_52_1 : PLift (rest 29 52 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_52 : Rows 29 52 53 := single (bind c_29_52_0.down c_29_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_94 : PLift (many 29 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_94 : Rows 29 94 95 := block c_29_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_22_0 : PLift (cut 30 22 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_22_1 : PLift (cut 30 22 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_22_2 : PLift (cut 30 22 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_22_3 : PLift (cut 30 22 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_22_4 : PLift (cut 30 22 35 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_22_5 : PLift (rest 30 22 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_22 : Rows 30 22 23 := single (bind c_30_22_0.down (bind c_30_22_1.down (bind c_30_22_2.down (bind c_30_22_3.down (bind c_30_22_4.down c_30_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_33 : PLift (many 30 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_33 : Rows 30 33 34 := block c_30_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_56_0 : PLift (cut 30 56 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_56_1 : PLift (cut 30 56 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_56_2 : PLift (cut 30 56 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_56_3 : PLift (cut 30 56 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_56_4 : PLift (rest 30 56 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_56 : Rows 30 56 57 := single (bind c_30_56_0.down (bind c_30_56_1.down (bind c_30_56_2.down (bind c_30_56_3.down c_30_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_0 : PLift (cut 30 61 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_1 : PLift (cut 30 61 5 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_2 : PLift (cut 30 61 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_3 : PLift (cut 30 61 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_4 : PLift (cut 30 61 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_5 : PLift (cut 30 61 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_6 : PLift (cut 30 61 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_7 : PLift (cut 30 61 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_8 : PLift (cut 30 61 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_61_9 : PLift (rest 30 61 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_61 : Rows 30 61 62 := single (bind c_30_61_0.down (bind c_30_61_1.down (bind c_30_61_2.down (bind c_30_61_3.down (bind c_30_61_4.down (bind c_30_61_5.down (bind c_30_61_6.down (bind c_30_61_7.down (bind c_30_61_8.down c_30_61_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_102_0 : PLift (cut 30 102 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_102_1 : PLift (rest 30 102 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_102 : Rows 30 102 103 := single (bind c_30_102_0.down c_30_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_19_0 : PLift (cut 31 19 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_19_1 : PLift (cut 31 19 21 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_19_2 : PLift (rest 31 19 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_19 : Rows 31 19 20 := single (bind c_31_19_0.down (bind c_31_19_1.down c_31_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_21_0 : PLift (cut 31 21 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_21_1 : PLift (cut 31 21 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_21_2 : PLift (cut 31 21 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_21_3 : PLift (cut 31 21 19 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_21_4 : PLift (cut 31 21 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_21_5 : PLift (cut 31 21 32 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_21_6 : PLift (rest 31 21 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_21 : Rows 31 21 22 := single (bind c_31_21_0.down (bind c_31_21_1.down (bind c_31_21_2.down (bind c_31_21_3.down (bind c_31_21_4.down (bind c_31_21_5.down c_31_21_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_43_0 : PLift (cut 31 43 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_43_1 : PLift (cut 31 43 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_43_2 : PLift (rest 31 43 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_43 : Rows 31 43 44 := single (bind c_31_43_0.down (bind c_31_43_1.down c_31_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_48 : PLift (many 31 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_48 : Rows 31 48 49 := block c_31_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_0 : PLift (cut 31 60 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_1 : PLift (cut 31 60 5 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_2 : PLift (cut 31 60 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_3 : PLift (cut 31 60 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_4 : PLift (cut 31 60 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_5 : PLift (cut 31 60 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_6 : PLift (cut 31 60 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_7 : PLift (cut 31 60 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_8 : PLift (cut 31 60 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_60_9 : PLift (rest 31 60 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_60 : Rows 31 60 61 := single (bind c_31_60_0.down (bind c_31_60_1.down (bind c_31_60_2.down (bind c_31_60_3.down (bind c_31_60_4.down (bind c_31_60_5.down (bind c_31_60_6.down (bind c_31_60_7.down (bind c_31_60_8.down c_31_60_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_76_0 : PLift (cut 31 76 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_76_1 : PLift (rest 31 76 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_76 : Rows 31 76 77 := single (bind c_31_76_0.down c_31_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_81 : PLift (many 31 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_81 : Rows 31 81 82 := block c_31_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_85_0 : PLift (cut 31 85 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_85_1 : PLift (rest 31 85 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_85 : Rows 31 85 86 := single (bind c_31_85_0.down c_31_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_89_0 : PLift (cut 31 89 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_89_1 : PLift (cut 31 89 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_89_2 : PLift (rest 31 89 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_89 : Rows 31 89 90 := single (bind c_31_89_0.down (bind c_31_89_1.down c_31_89_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_3_0 : PLift (cut 32 3 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_3_1 : PLift (rest 32 3 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_3 : Rows 32 3 4 := single (bind c_32_3_0.down c_32_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_4_0 : PLift (cut 32 4 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_4_1 : PLift (rest 32 4 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_4 : Rows 32 4 5 := single (bind c_32_4_0.down c_32_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_13_0 : PLift (cut 32 13 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_13_1 : PLift (rest 32 13 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_13 : Rows 32 13 14 := single (bind c_32_13_0.down c_32_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_21_0 : PLift (cut 32 21 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_21_1 : PLift (cut 32 21 29 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_21_2 : PLift (rest 32 21 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_21 : Rows 32 21 22 := single (bind c_32_21_0.down (bind c_32_21_1.down c_32_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_82 : PLift (many 32 82 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_82 : Rows 32 82 85 := block c_32_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_90 : PLift (many 32 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_90 : Rows 32 90 91 := block c_32_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_3 : PLift (many 33 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_3 : Rows 33 3 4 := block c_33_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_12_0 : PLift (cut 33 12 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_12_1 : PLift (cut 33 12 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_12_2 : PLift (cut 33 12 14 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_12_3 : PLift (rest 33 12 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_12 : Rows 33 12 13 := single (bind c_33_12_0.down (bind c_33_12_1.down (bind c_33_12_2.down c_33_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_30_0 : PLift (cut 33 30 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_30_1 : PLift (cut 33 30 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_30_2 : PLift (cut 33 30 24 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_30_3 : PLift (rest 33 30 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_30 : Rows 33 30 31 := single (bind c_33_30_0.down (bind c_33_30_1.down (bind c_33_30_2.down c_33_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_49 : PLift (many 33 49 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_49 : Rows 33 49 51 := block c_33_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_54 : PLift (many 33 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_54 : Rows 33 54 55 := block c_33_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_58_0 : PLift (cut 33 58 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_58_1 : PLift (rest 33 58 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_58 : Rows 33 58 59 := single (bind c_33_58_0.down c_33_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_64_0 : PLift (cut 33 64 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_64_1 : PLift (rest 33 64 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_64 : Rows 33 64 65 := single (bind c_33_64_0.down c_33_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_0 : PLift (cut 33 72 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_1 : PLift (cut 33 72 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_2 : PLift (cut 33 72 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_3 : PLift (cut 33 72 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_4 : PLift (cut 33 72 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_5 : PLift (cut 33 72 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_6 : PLift (cut 33 72 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_72_7 : PLift (rest 33 72 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_72 : Rows 33 72 73 := single (bind c_33_72_0.down (bind c_33_72_1.down (bind c_33_72_2.down (bind c_33_72_3.down (bind c_33_72_4.down (bind c_33_72_5.down (bind c_33_72_6.down c_33_72_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_101 : PLift (many 33 101 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_101 : Rows 33 101 103 := block c_33_101.down

end KThree.SupportBatch3
