import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_20_0 : PLift (cut 20 20 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_20_1 : PLift (cut 20 20 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_20_2 : PLift (rest 20 20 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_20 : Rows 20 20 21 := single (bind c_20_20_0.down (bind c_20_20_1.down c_20_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_33_0 : PLift (cut 20 33 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_33_1 : PLift (rest 20 33 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_33 : Rows 20 33 34 := single (bind c_20_33_0.down c_20_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_60_0 : PLift (cut 20 60 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_60_1 : PLift (cut 20 60 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_60_2 : PLift (rest 20 60 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_60 : Rows 20 60 61 := single (bind c_20_60_0.down (bind c_20_60_1.down c_20_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_72 : PLift (many 20 72 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_72 : Rows 20 72 77 := block c_20_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_90 : PLift (many 20 90 11 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_90 : Rows 20 90 101 := block c_20_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_30 : PLift (many 21 30 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_30 : Rows 21 30 32 := block c_21_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_74 : PLift (many 21 74 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_74 : Rows 21 74 76 := block c_21_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_77_0 : PLift (cut 21 77 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_77_1 : PLift (cut 21 77 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_77_2 : PLift (rest 21 77 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_77 : Rows 21 77 78 := single (bind c_21_77_0.down (bind c_21_77_1.down c_21_77_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_4_0 : PLift (cut 22 4 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_4_1 : PLift (rest 22 4 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_4 : Rows 22 4 5 := single (bind c_22_4_0.down c_22_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_20_0 : PLift (cut 22 20 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_20_1 : PLift (cut 22 20 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_20_2 : PLift (rest 22 20 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_20 : Rows 22 20 21 := single (bind c_22_20_0.down (bind c_22_20_1.down c_22_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_21 : PLift (many 22 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_21 : Rows 22 21 22 := block c_22_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_22_0 : PLift (cut 22 22 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_22_1 : PLift (cut 22 22 27 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_22_2 : PLift (rest 22 22 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_22 : Rows 22 22 23 := single (bind c_22_22_0.down (bind c_22_22_1.down c_22_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_50 : PLift (many 22 50 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_50 : Rows 22 50 58 := block c_22_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_10_0 : PLift (cut 23 10 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_10_1 : PLift (cut 23 10 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_10_2 : PLift (cut 23 10 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_10_3 : PLift (cut 23 10 23 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_10_4 : PLift (rest 23 10 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_10 : Rows 23 10 11 := single (bind c_23_10_0.down (bind c_23_10_1.down (bind c_23_10_2.down (bind c_23_10_3.down c_23_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_28_0 : PLift (cut 23 28 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_28_1 : PLift (cut 23 28 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_28_2 : PLift (cut 23 28 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_28_3 : PLift (rest 23 28 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_28 : Rows 23 28 29 := single (bind c_23_28_0.down (bind c_23_28_1.down (bind c_23_28_2.down c_23_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_39_0 : PLift (cut 23 39 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_39_1 : PLift (cut 23 39 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_39_2 : PLift (cut 23 39 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_39_3 : PLift (rest 23 39 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_39 : Rows 23 39 40 := single (bind c_23_39_0.down (bind c_23_39_1.down (bind c_23_39_2.down c_23_39_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_50 : PLift (many 23 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_50 : Rows 23 50 51 := block c_23_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_66 : PLift (many 23 66 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_66 : Rows 23 66 71 := block c_23_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_75 : PLift (many 23 75 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_75 : Rows 23 75 77 := block c_23_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_7_0 : PLift (cut 24 7 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_7_1 : PLift (rest 24 7 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_7 : Rows 24 7 8 := single (bind c_24_7_0.down c_24_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_25_0 : PLift (cut 24 25 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_25_1 : PLift (cut 24 25 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_25_2 : PLift (cut 24 25 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_25_3 : PLift (cut 24 25 23 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_25_4 : PLift (rest 24 25 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_25 : Rows 24 25 26 := single (bind c_24_25_0.down (bind c_24_25_1.down (bind c_24_25_2.down (bind c_24_25_3.down c_24_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_31 : PLift (many 24 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_31 : Rows 24 31 32 := block c_24_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_16_0 : PLift (cut 25 16 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_16_1 : PLift (cut 25 16 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_16_2 : PLift (cut 25 16 12 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_16_3 : PLift (cut 25 16 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_16_4 : PLift (rest 25 16 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_16 : Rows 25 16 17 := single (bind c_25_16_0.down (bind c_25_16_1.down (bind c_25_16_2.down (bind c_25_16_3.down c_25_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_18_0 : PLift (cut 25 18 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_18_1 : PLift (cut 25 18 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_18_2 : PLift (cut 25 18 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_18_3 : PLift (cut 25 18 27 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_18_4 : PLift (rest 25 18 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_18 : Rows 25 18 19 := single (bind c_25_18_0.down (bind c_25_18_1.down (bind c_25_18_2.down (bind c_25_18_3.down c_25_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_26_0 : PLift (cut 25 26 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_26_1 : PLift (cut 25 26 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_26_2 : PLift (cut 25 26 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_26_3 : PLift (cut 25 26 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_26_4 : PLift (rest 25 26 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_26 : Rows 25 26 27 := single (bind c_25_26_0.down (bind c_25_26_1.down (bind c_25_26_2.down (bind c_25_26_3.down c_25_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_42_0 : PLift (cut 25 42 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_42_1 : PLift (rest 25 42 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_42 : Rows 25 42 43 := single (bind c_25_42_0.down c_25_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_0 : PLift (cut 25 57 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_1 : PLift (cut 25 57 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_2 : PLift (cut 25 57 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_3 : PLift (cut 25 57 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_4 : PLift (cut 25 57 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_5 : PLift (cut 25 57 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_6 : PLift (cut 25 57 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_7 : PLift (cut 25 57 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_57_8 : PLift (rest 25 57 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_57 : Rows 25 57 58 := single (bind c_25_57_0.down (bind c_25_57_1.down (bind c_25_57_2.down (bind c_25_57_3.down (bind c_25_57_4.down (bind c_25_57_5.down (bind c_25_57_6.down (bind c_25_57_7.down c_25_57_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_0 : PLift (many 26 0 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_0 : Rows 26 0 2 := block c_26_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_38 : PLift (many 26 38 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_38 : Rows 26 38 40 := block c_26_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_55 : PLift (many 26 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_55 : Rows 26 55 56 := block c_26_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_62_0 : PLift (cut 26 62 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_62_1 : PLift (cut 26 62 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_62_2 : PLift (rest 26 62 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_62 : Rows 26 62 63 := single (bind c_26_62_0.down (bind c_26_62_1.down c_26_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_68_0 : PLift (cut 26 68 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_68_1 : PLift (rest 26 68 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_68 : Rows 26 68 69 := single (bind c_26_68_0.down c_26_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_69_0 : PLift (cut 26 69 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_69_1 : PLift (cut 26 69 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_69_2 : PLift (rest 26 69 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_69 : Rows 26 69 70 := single (bind c_26_69_0.down (bind c_26_69_1.down c_26_69_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_86_0 : PLift (cut 26 86 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_86_1 : PLift (rest 26 86 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_86 : Rows 26 86 87 := single (bind c_26_86_0.down c_26_86_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_102 : PLift (many 26 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_102 : Rows 26 102 103 := block c_26_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_25_0 : PLift (cut 27 25 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_25_1 : PLift (cut 27 25 25 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_25_2 : PLift (rest 27 25 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_25 : Rows 27 25 26 := single (bind c_27_25_0.down (bind c_27_25_1.down c_27_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_51_0 : PLift (cut 27 51 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_51_1 : PLift (cut 27 51 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_51_2 : PLift (cut 27 51 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_51_3 : PLift (rest 27 51 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_51 : Rows 27 51 52 := single (bind c_27_51_0.down (bind c_27_51_1.down (bind c_27_51_2.down c_27_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_55_0 : PLift (cut 27 55 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_55_1 : PLift (rest 27 55 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_55 : Rows 27 55 56 := single (bind c_27_55_0.down c_27_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_92_0 : PLift (cut 27 92 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_92_1 : PLift (rest 27 92 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_92 : Rows 27 92 93 := single (bind c_27_92_0.down c_27_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_9_0 : PLift (cut 28 9 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_9_1 : PLift (cut 28 9 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_9_2 : PLift (cut 28 9 15 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_9_3 : PLift (cut 28 9 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_9_4 : PLift (cut 28 9 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_9_5 : PLift (rest 28 9 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_9 : Rows 28 9 10 := single (bind c_28_9_0.down (bind c_28_9_1.down (bind c_28_9_2.down (bind c_28_9_3.down (bind c_28_9_4.down c_28_9_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_19_0 : PLift (cut 28 19 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_19_1 : PLift (rest 28 19 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_19 : Rows 28 19 20 := single (bind c_28_19_0.down c_28_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_47_0 : PLift (cut 28 47 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_47_1 : PLift (rest 28 47 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_47 : Rows 28 47 48 := single (bind c_28_47_0.down c_28_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_90 : PLift (many 28 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_90 : Rows 28 90 91 := block c_28_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_103 : PLift (many 28 103 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_103 : Rows 28 103 105 := block c_28_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_18_0 : PLift (cut 29 18 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_18_1 : PLift (rest 29 18 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_18 : Rows 29 18 19 := single (bind c_29_18_0.down c_29_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_21_0 : PLift (cut 29 21 0 45 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_21_1 : PLift (rest 29 21 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_21 : Rows 29 21 22 := single (bind c_29_21_0.down c_29_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_34_0 : PLift (cut 29 34 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_34_1 : PLift (cut 29 34 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_34_2 : PLift (cut 29 34 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_34_3 : PLift (rest 29 34 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_34 : Rows 29 34 35 := single (bind c_29_34_0.down (bind c_29_34_1.down (bind c_29_34_2.down c_29_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_41_0 : PLift (cut 29 41 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_41_1 : PLift (rest 29 41 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_41 : Rows 29 41 42 := single (bind c_29_41_0.down c_29_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_45 : PLift (many 29 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_45 : Rows 29 45 46 := block c_29_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_50 : PLift (many 29 50 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_50 : Rows 29 50 52 := block c_29_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_60_0 : PLift (cut 29 60 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_60_1 : PLift (cut 29 60 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_60_2 : PLift (cut 29 60 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_60_3 : PLift (rest 29 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_60 : Rows 29 60 61 := single (bind c_29_60_0.down (bind c_29_60_1.down (bind c_29_60_2.down c_29_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_63_0 : PLift (cut 29 63 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_63_1 : PLift (rest 29 63 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_63 : Rows 29 63 64 := single (bind c_29_63_0.down c_29_63_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_67_0 : PLift (cut 29 67 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_67_1 : PLift (rest 29 67 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_67 : Rows 29 67 68 := single (bind c_29_67_0.down c_29_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_72_0 : PLift (cut 29 72 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_72_1 : PLift (cut 29 72 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_72_2 : PLift (cut 29 72 16 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_72_3 : PLift (rest 29 72 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_72 : Rows 29 72 73 := single (bind c_29_72_0.down (bind c_29_72_1.down (bind c_29_72_2.down c_29_72_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_75_0 : PLift (cut 29 75 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_75_1 : PLift (cut 29 75 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_75_2 : PLift (cut 29 75 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_75_3 : PLift (cut 29 75 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_75_4 : PLift (cut 29 75 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_75_5 : PLift (rest 29 75 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_75 : Rows 29 75 76 := single (bind c_29_75_0.down (bind c_29_75_1.down (bind c_29_75_2.down (bind c_29_75_3.down (bind c_29_75_4.down c_29_75_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_107 : PLift (many 29 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_107 : Rows 29 107 108 := block c_29_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_11 : PLift (many 30 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_11 : Rows 30 11 12 := block c_30_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_14_0 : PLift (cut 30 14 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_14_1 : PLift (cut 30 14 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_14_2 : PLift (cut 30 14 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_14_3 : PLift (cut 30 14 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_14_4 : PLift (cut 30 14 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_14_5 : PLift (cut 30 14 40 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_14_6 : PLift (rest 30 14 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_14 : Rows 30 14 15 := single (bind c_30_14_0.down (bind c_30_14_1.down (bind c_30_14_2.down (bind c_30_14_3.down (bind c_30_14_4.down (bind c_30_14_5.down c_30_14_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_24_0 : PLift (cut 30 24 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_24_1 : PLift (cut 30 24 29 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_24_2 : PLift (cut 30 24 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_24_3 : PLift (rest 30 24 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_24 : Rows 30 24 25 := single (bind c_30_24_0.down (bind c_30_24_1.down (bind c_30_24_2.down c_30_24_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_43_0 : PLift (cut 30 43 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_43_1 : PLift (cut 30 43 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_43_2 : PLift (cut 30 43 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_43_3 : PLift (cut 30 43 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_43_4 : PLift (rest 30 43 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_43 : Rows 30 43 44 := single (bind c_30_43_0.down (bind c_30_43_1.down (bind c_30_43_2.down (bind c_30_43_3.down c_30_43_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_48 : PLift (many 30 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_48 : Rows 30 48 49 := block c_30_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_49_0 : PLift (cut 30 49 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_49_1 : PLift (rest 30 49 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_49 : Rows 30 49 50 := single (bind c_30_49_0.down c_30_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_0 : PLift (cut 30 53 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_1 : PLift (cut 30 53 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_2 : PLift (cut 30 53 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_3 : PLift (cut 30 53 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_4 : PLift (cut 30 53 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_5 : PLift (cut 30 53 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_6 : PLift (cut 30 53 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_7 : PLift (cut 30 53 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_8 : PLift (cut 30 53 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_9 : PLift (cut 30 53 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_53_10 : PLift (rest 30 53 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_53 : Rows 30 53 54 := single (bind c_30_53_0.down (bind c_30_53_1.down (bind c_30_53_2.down (bind c_30_53_3.down (bind c_30_53_4.down (bind c_30_53_5.down (bind c_30_53_6.down (bind c_30_53_7.down (bind c_30_53_8.down (bind c_30_53_9.down c_30_53_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_0 : PLift (cut 30 60 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_1 : PLift (cut 30 60 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_2 : PLift (cut 30 60 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_3 : PLift (cut 30 60 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_4 : PLift (cut 30 60 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_5 : PLift (cut 30 60 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_6 : PLift (cut 30 60 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_7 : PLift (cut 30 60 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_60_8 : PLift (rest 30 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_60 : Rows 30 60 61 := single (bind c_30_60_0.down (bind c_30_60_1.down (bind c_30_60_2.down (bind c_30_60_3.down (bind c_30_60_4.down (bind c_30_60_5.down (bind c_30_60_6.down (bind c_30_60_7.down c_30_60_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_66_0 : PLift (cut 30 66 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_66_1 : PLift (cut 30 66 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_66_2 : PLift (cut 30 66 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_66_3 : PLift (cut 30 66 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_66_4 : PLift (cut 30 66 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_66_5 : PLift (rest 30 66 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_66 : Rows 30 66 67 := single (bind c_30_66_0.down (bind c_30_66_1.down (bind c_30_66_2.down (bind c_30_66_3.down (bind c_30_66_4.down c_30_66_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_78_0 : PLift (cut 30 78 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_78_1 : PLift (rest 30 78 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_78 : Rows 30 78 79 := single (bind c_30_78_0.down c_30_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_103_0 : PLift (cut 30 103 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_103_1 : PLift (cut 30 103 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_103_2 : PLift (cut 30 103 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_103_3 : PLift (rest 30 103 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_103 : Rows 30 103 104 := single (bind c_30_103_0.down (bind c_30_103_1.down (bind c_30_103_2.down c_30_103_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_112_0 : PLift (cut 30 112 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_112_1 : PLift (cut 30 112 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_112_2 : PLift (rest 30 112 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_112 : Rows 30 112 113 := single (bind c_30_112_0.down (bind c_30_112_1.down c_30_112_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_5_0 : PLift (cut 31 5 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_5_1 : PLift (cut 31 5 3 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_5_2 : PLift (cut 31 5 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_5_3 : PLift (rest 31 5 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_5 : Rows 31 5 6 := single (bind c_31_5_0.down (bind c_31_5_1.down (bind c_31_5_2.down c_31_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_38_0 : PLift (cut 31 38 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_38_1 : PLift (cut 31 38 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_38_2 : PLift (rest 31 38 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_38 : Rows 31 38 39 := single (bind c_31_38_0.down (bind c_31_38_1.down c_31_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_39 : PLift (many 31 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_39 : Rows 31 39 40 := block c_31_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_0 : PLift (cut 31 53 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_1 : PLift (cut 31 53 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_2 : PLift (cut 31 53 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_3 : PLift (cut 31 53 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_4 : PLift (cut 31 53 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_5 : PLift (cut 31 53 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_6 : PLift (cut 31 53 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_7 : PLift (cut 31 53 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_8 : PLift (cut 31 53 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_53_9 : PLift (rest 31 53 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_53 : Rows 31 53 54 := single (bind c_31_53_0.down (bind c_31_53_1.down (bind c_31_53_2.down (bind c_31_53_3.down (bind c_31_53_4.down (bind c_31_53_5.down (bind c_31_53_6.down (bind c_31_53_7.down (bind c_31_53_8.down c_31_53_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_98_0 : PLift (cut 31 98 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_98_1 : PLift (rest 31 98 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_98 : Rows 31 98 99 := single (bind c_31_98_0.down c_31_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_99 : PLift (many 31 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_99 : Rows 31 99 100 := block c_31_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_100_0 : PLift (cut 31 100 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_100_1 : PLift (cut 31 100 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_100_2 : PLift (rest 31 100 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_100 : Rows 31 100 101 := single (bind c_31_100_0.down (bind c_31_100_1.down c_31_100_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_102_0 : PLift (cut 31 102 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_102_1 : PLift (rest 31 102 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_102 : Rows 31 102 103 := single (bind c_31_102_0.down c_31_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_6_0 : PLift (cut 32 6 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_6_1 : PLift (rest 32 6 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_6 : Rows 32 6 7 := single (bind c_32_6_0.down c_32_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_15_0 : PLift (cut 32 15 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_15_1 : PLift (cut 32 15 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_15_2 : PLift (rest 32 15 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_15 : Rows 32 15 16 := single (bind c_32_15_0.down (bind c_32_15_1.down c_32_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_27_0 : PLift (cut 32 27 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_27_1 : PLift (cut 32 27 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_27_2 : PLift (cut 32 27 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_27_3 : PLift (cut 32 27 37 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_27_4 : PLift (rest 32 27 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_27 : Rows 32 27 28 := single (bind c_32_27_0.down (bind c_32_27_1.down (bind c_32_27_2.down (bind c_32_27_3.down c_32_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_30_0 : PLift (cut 32 30 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_30_1 : PLift (cut 32 30 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_30_2 : PLift (cut 32 30 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_30_3 : PLift (cut 32 30 25 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_30_4 : PLift (rest 32 30 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_30 : Rows 32 30 31 := single (bind c_32_30_0.down (bind c_32_30_1.down (bind c_32_30_2.down (bind c_32_30_3.down c_32_30_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_36_0 : PLift (cut 32 36 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_36_1 : PLift (cut 32 36 3 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_36_2 : PLift (cut 32 36 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_36_3 : PLift (cut 32 36 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_36_4 : PLift (cut 32 36 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_36_5 : PLift (cut 32 36 29 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_36_6 : PLift (rest 32 36 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_36 : Rows 32 36 37 := single (bind c_32_36_0.down (bind c_32_36_1.down (bind c_32_36_2.down (bind c_32_36_3.down (bind c_32_36_4.down (bind c_32_36_5.down c_32_36_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_37_0 : PLift (cut 32 37 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_37_1 : PLift (cut 32 37 22 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_37_2 : PLift (rest 32 37 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_37 : Rows 32 37 38 := single (bind c_32_37_0.down (bind c_32_37_1.down c_32_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_40_0 : PLift (cut 32 40 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_40_1 : PLift (rest 32 40 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_40 : Rows 32 40 41 := single (bind c_32_40_0.down c_32_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_71_0 : PLift (cut 32 71 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_71_1 : PLift (cut 32 71 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_71_2 : PLift (cut 32 71 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_71_3 : PLift (cut 32 71 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_71_4 : PLift (rest 32 71 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_71 : Rows 32 71 72 := single (bind c_32_71_0.down (bind c_32_71_1.down (bind c_32_71_2.down (bind c_32_71_3.down c_32_71_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_97 : PLift (many 32 97 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_97 : Rows 32 97 99 := block c_32_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_106 : PLift (many 32 106 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_106 : Rows 32 106 108 := block c_32_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_20_0 : PLift (cut 33 20 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_20_1 : PLift (cut 33 20 24 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_20_2 : PLift (rest 33 20 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_20 : Rows 33 20 21 := single (bind c_33_20_0.down (bind c_33_20_1.down c_33_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_25_0 : PLift (cut 33 25 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_25_1 : PLift (cut 33 25 27 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_25_2 : PLift (rest 33 25 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_25 : Rows 33 25 26 := single (bind c_33_25_0.down (bind c_33_25_1.down c_33_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_38_0 : PLift (cut 33 38 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_38_1 : PLift (cut 33 38 23 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_38_2 : PLift (rest 33 38 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_38 : Rows 33 38 39 := single (bind c_33_38_0.down (bind c_33_38_1.down c_33_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_45 : PLift (many 33 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_45 : Rows 33 45 46 := block c_33_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_48_0 : PLift (cut 33 48 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_48_1 : PLift (rest 33 48 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_48 : Rows 33 48 49 := single (bind c_33_48_0.down c_33_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_55_0 : PLift (cut 33 55 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_55_1 : PLift (rest 33 55 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_55 : Rows 33 55 56 := single (bind c_33_55_0.down c_33_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_66 : PLift (many 33 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_66 : Rows 33 66 67 := block c_33_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_71_0 : PLift (cut 33 71 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_71_1 : PLift (cut 33 71 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_71_2 : PLift (rest 33 71 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_71 : Rows 33 71 72 := single (bind c_33_71_0.down (bind c_33_71_1.down c_33_71_2.down))

end KThree.SupportBatch3
