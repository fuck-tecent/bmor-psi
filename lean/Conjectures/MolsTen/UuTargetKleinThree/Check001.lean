import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_8 : PLift (many 0 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_8 : Rows 0 8 9 := block c_0_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_33 : PLift (many 0 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_33 : Rows 0 33 34 := block c_0_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_58_0 : PLift (cut 0 58 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_58_1 : PLift (cut 0 58 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_58_2 : PLift (cut 0 58 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_58_3 : PLift (rest 0 58 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_58 : Rows 0 58 59 := single (bind c_0_58_0.down (bind c_0_58_1.down (bind c_0_58_2.down c_0_58_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_7_0 : PLift (cut 1 7 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_7_1 : PLift (rest 1 7 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_7 : Rows 1 7 8 := single (bind c_1_7_0.down c_1_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_13 : PLift (many 1 13 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_13 : Rows 1 13 15 := block c_1_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_18_0 : PLift (cut 1 18 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_18_1 : PLift (cut 1 18 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_18_2 : PLift (rest 1 18 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_18 : Rows 1 18 19 := single (bind c_1_18_0.down (bind c_1_18_1.down c_1_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_19_0 : PLift (cut 1 19 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_19_1 : PLift (cut 1 19 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_19_2 : PLift (cut 1 19 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_19_3 : PLift (rest 1 19 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_19 : Rows 1 19 20 := single (bind c_1_19_0.down (bind c_1_19_1.down (bind c_1_19_2.down c_1_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_30_0 : PLift (cut 1 30 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_30_1 : PLift (rest 1 30 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_30 : Rows 1 30 31 := single (bind c_1_30_0.down c_1_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_48_0 : PLift (cut 1 48 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_48_1 : PLift (rest 1 48 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_48 : Rows 1 48 49 := single (bind c_1_48_0.down c_1_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_50 : PLift (many 1 50 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_50 : Rows 1 50 52 := block c_1_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_89 : PLift (many 1 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_89 : Rows 1 89 90 := block c_1_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_4 : PLift (many 2 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_4 : Rows 2 4 5 := block c_2_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_12_0 : PLift (cut 2 12 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_12_1 : PLift (rest 2 12 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_12 : Rows 2 12 13 := single (bind c_2_12_0.down c_2_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_14_0 : PLift (cut 2 14 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_14_1 : PLift (rest 2 14 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_14 : Rows 2 14 15 := single (bind c_2_14_0.down c_2_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_17 : PLift (many 2 17 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_17 : Rows 2 17 18 := block c_2_17.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_19_0 : PLift (cut 2 19 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_19_1 : PLift (rest 2 19 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_19 : Rows 2 19 20 := single (bind c_2_19_0.down c_2_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_39 : PLift (many 2 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_39 : Rows 2 39 40 := block c_2_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_59_0 : PLift (cut 2 59 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_59_1 : PLift (rest 2 59 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_59 : Rows 2 59 60 := single (bind c_2_59_0.down c_2_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_64_0 : PLift (cut 2 64 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_64_1 : PLift (cut 2 64 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_64_2 : PLift (rest 2 64 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_64 : Rows 2 64 65 := single (bind c_2_64_0.down (bind c_2_64_1.down c_2_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_8_0 : PLift (cut 3 8 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_8_1 : PLift (cut 3 8 12 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_8_2 : PLift (rest 3 8 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_8 : Rows 3 8 9 := single (bind c_3_8_0.down (bind c_3_8_1.down c_3_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_12 : PLift (many 3 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_12 : Rows 3 12 13 := block c_3_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_58_0 : PLift (cut 3 58 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_58_1 : PLift (rest 3 58 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_58 : Rows 3 58 59 := single (bind c_3_58_0.down c_3_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_71 : PLift (many 3 71 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_71 : Rows 3 71 73 := block c_3_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_3_0 : PLift (cut 4 3 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_3_1 : PLift (rest 4 3 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_3 : Rows 4 3 4 := single (bind c_4_3_0.down c_4_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_8_0 : PLift (cut 4 8 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_8_1 : PLift (rest 4 8 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_8 : Rows 4 8 9 := single (bind c_4_8_0.down c_4_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_15_0 : PLift (cut 4 15 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_15_1 : PLift (cut 4 15 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_15_2 : PLift (rest 4 15 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_15 : Rows 4 15 16 := single (bind c_4_15_0.down (bind c_4_15_1.down c_4_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_22_0 : PLift (cut 4 22 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_22_1 : PLift (cut 4 22 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_22_2 : PLift (rest 4 22 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_22 : Rows 4 22 23 := single (bind c_4_22_0.down (bind c_4_22_1.down c_4_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_40_0 : PLift (cut 4 40 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_40_1 : PLift (rest 4 40 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_40 : Rows 4 40 41 := single (bind c_4_40_0.down c_4_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_42 : PLift (many 4 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_42 : Rows 4 42 43 := block c_4_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_56 : PLift (many 4 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_56 : Rows 4 56 57 := block c_4_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_65 : PLift (many 4 65 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_65 : Rows 4 65 68 := block c_4_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_89 : PLift (many 4 89 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_89 : Rows 4 89 93 := block c_4_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_0_0 : PLift (cut 5 0 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_0_1 : PLift (cut 5 0 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_0_2 : PLift (cut 5 0 16 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_0_3 : PLift (cut 5 0 31 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_0_4 : PLift (rest 5 0 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_0 : Rows 5 0 1 := single (bind c_5_0_0.down (bind c_5_0_1.down (bind c_5_0_2.down (bind c_5_0_3.down c_5_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_6 : PLift (many 5 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_6 : Rows 5 6 8 := block c_5_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_11 : PLift (many 5 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_11 : Rows 5 11 12 := block c_5_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_21_0 : PLift (cut 5 21 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_21_1 : PLift (cut 5 21 30 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_21_2 : PLift (rest 5 21 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_21 : Rows 5 21 22 := single (bind c_5_21_0.down (bind c_5_21_1.down c_5_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_38 : PLift (many 5 38 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_38 : Rows 5 38 40 := block c_5_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_46 : PLift (many 5 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_46 : Rows 5 46 47 := block c_5_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_79 : PLift (many 5 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_79 : Rows 5 79 81 := block c_5_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_95_0 : PLift (cut 5 95 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_95_1 : PLift (rest 5 95 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_95 : Rows 5 95 96 := single (bind c_5_95_0.down c_5_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_6 : PLift (many 6 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_6 : Rows 6 6 7 := block c_6_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_12_0 : PLift (cut 6 12 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_12_1 : PLift (cut 6 12 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_12_2 : PLift (cut 6 12 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_12_3 : PLift (rest 6 12 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_12 : Rows 6 12 13 := single (bind c_6_12_0.down (bind c_6_12_1.down (bind c_6_12_2.down c_6_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_24_0 : PLift (cut 6 24 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_24_1 : PLift (cut 6 24 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_24_2 : PLift (rest 6 24 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_24 : Rows 6 24 25 := single (bind c_6_24_0.down (bind c_6_24_1.down c_6_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_113 : PLift (many 6 113 27 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_113 : Rows 6 113 140 := block c_6_113.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_11_0 : PLift (cut 7 11 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_11_1 : PLift (rest 7 11 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_11 : Rows 7 11 12 := single (bind c_7_11_0.down c_7_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_24 : PLift (many 7 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_24 : Rows 7 24 25 := block c_7_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_36_0 : PLift (cut 7 36 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_36_1 : PLift (rest 7 36 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_36 : Rows 7 36 37 := single (bind c_7_36_0.down c_7_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_69 : PLift (many 7 69 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_69 : Rows 7 69 70 := block c_7_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_79 : PLift (many 7 79 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_79 : Rows 7 79 80 := block c_7_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_92_0 : PLift (cut 7 92 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_92_1 : PLift (cut 7 92 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_92_2 : PLift (cut 7 92 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_92_3 : PLift (cut 7 92 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_92_4 : PLift (rest 7 92 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_92 : Rows 7 92 93 := single (bind c_7_92_0.down (bind c_7_92_1.down (bind c_7_92_2.down (bind c_7_92_3.down c_7_92_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_101_0 : PLift (cut 7 101 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_101_1 : PLift (rest 7 101 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_101 : Rows 7 101 102 := single (bind c_7_101_0.down c_7_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_28_0 : PLift (cut 8 28 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_28_1 : PLift (cut 8 28 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_28_2 : PLift (cut 8 28 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_28_3 : PLift (cut 8 28 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_28_4 : PLift (cut 8 28 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_28_5 : PLift (cut 8 28 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_28_6 : PLift (rest 8 28 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_28 : Rows 8 28 29 := single (bind c_8_28_0.down (bind c_8_28_1.down (bind c_8_28_2.down (bind c_8_28_3.down (bind c_8_28_4.down (bind c_8_28_5.down c_8_28_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_1_0 : PLift (cut 9 1 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_1_1 : PLift (rest 9 1 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_1 : Rows 9 1 2 := single (bind c_9_1_0.down c_9_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_4_0 : PLift (cut 9 4 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_4_1 : PLift (cut 9 4 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_4_2 : PLift (rest 9 4 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_4 : Rows 9 4 5 := single (bind c_9_4_0.down (bind c_9_4_1.down c_9_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_8_0 : PLift (cut 9 8 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_8_1 : PLift (rest 9 8 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_8 : Rows 9 8 9 := single (bind c_9_8_0.down c_9_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_9_0 : PLift (cut 9 9 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_9_1 : PLift (cut 9 9 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_9_2 : PLift (cut 9 9 2 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_9_3 : PLift (rest 9 9 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_9 : Rows 9 9 10 := single (bind c_9_9_0.down (bind c_9_9_1.down (bind c_9_9_2.down c_9_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_15_0 : PLift (cut 9 15 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_15_1 : PLift (cut 9 15 20 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_15_2 : PLift (rest 9 15 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_15 : Rows 9 15 16 := single (bind c_9_15_0.down (bind c_9_15_1.down c_9_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_18_0 : PLift (cut 9 18 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_18_1 : PLift (rest 9 18 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_18 : Rows 9 18 19 := single (bind c_9_18_0.down c_9_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_22_0 : PLift (cut 9 22 0 40 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_22_1 : PLift (rest 9 22 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_22 : Rows 9 22 23 := single (bind c_9_22_0.down c_9_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_31_0 : PLift (cut 9 31 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_31_1 : PLift (cut 9 31 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_31_2 : PLift (cut 9 31 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_31_3 : PLift (cut 9 31 19 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_31_4 : PLift (rest 9 31 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_31 : Rows 9 31 32 := single (bind c_9_31_0.down (bind c_9_31_1.down (bind c_9_31_2.down (bind c_9_31_3.down c_9_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_56_0 : PLift (cut 9 56 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_56_1 : PLift (rest 9 56 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_56 : Rows 9 56 57 := single (bind c_9_56_0.down c_9_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_97 : PLift (many 9 97 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_97 : Rows 9 97 100 := block c_9_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_5 : PLift (many 10 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_5 : Rows 10 5 6 := block c_10_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_31_0 : PLift (cut 10 31 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_31_1 : PLift (cut 10 31 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_31_2 : PLift (cut 10 31 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_31_3 : PLift (cut 10 31 31 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_31_4 : PLift (rest 10 31 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_31 : Rows 10 31 32 := single (bind c_10_31_0.down (bind c_10_31_1.down (bind c_10_31_2.down (bind c_10_31_3.down c_10_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_35_0 : PLift (cut 10 35 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_35_1 : PLift (cut 10 35 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_35_2 : PLift (rest 10 35 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_35 : Rows 10 35 36 := single (bind c_10_35_0.down (bind c_10_35_1.down c_10_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_39_0 : PLift (cut 10 39 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_39_1 : PLift (rest 10 39 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_39 : Rows 10 39 40 := single (bind c_10_39_0.down c_10_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_64_0 : PLift (cut 10 64 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_64_1 : PLift (cut 10 64 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_64_2 : PLift (cut 10 64 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_64_3 : PLift (rest 10 64 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_64 : Rows 10 64 65 := single (bind c_10_64_0.down (bind c_10_64_1.down (bind c_10_64_2.down c_10_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_75_0 : PLift (cut 10 75 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_75_1 : PLift (rest 10 75 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_75 : Rows 10 75 76 := single (bind c_10_75_0.down c_10_75_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_84_0 : PLift (cut 10 84 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_84_1 : PLift (rest 10 84 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_84 : Rows 10 84 85 := single (bind c_10_84_0.down c_10_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_97 : PLift (many 10 97 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_97 : Rows 10 97 100 := block c_10_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_103 : PLift (many 10 103 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_103 : Rows 10 103 104 := block c_10_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_27_0 : PLift (cut 11 27 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_27_1 : PLift (rest 11 27 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_27 : Rows 11 27 28 := single (bind c_11_27_0.down c_11_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_59_0 : PLift (cut 11 59 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_59_1 : PLift (rest 11 59 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_59 : Rows 11 59 60 := single (bind c_11_59_0.down c_11_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_60_0 : PLift (cut 11 60 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_60_1 : PLift (cut 11 60 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_60_2 : PLift (rest 11 60 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_60 : Rows 11 60 61 := single (bind c_11_60_0.down (bind c_11_60_1.down c_11_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_10 : PLift (many 12 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_10 : Rows 12 10 11 := block c_12_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_57_0 : PLift (cut 12 57 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_57_1 : PLift (rest 12 57 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_57 : Rows 12 57 58 := single (bind c_12_57_0.down c_12_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_94 : PLift (many 12 94 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_94 : Rows 12 94 96 := block c_12_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_18 : PLift (many 13 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_18 : Rows 13 18 19 := block c_13_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_0 : PLift (cut 13 20 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_1 : PLift (cut 13 20 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_2 : PLift (cut 13 20 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_3 : PLift (cut 13 20 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_4 : PLift (cut 13 20 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_5 : PLift (cut 13 20 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_6 : PLift (cut 13 20 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_7 : PLift (cut 13 20 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_8 : PLift (cut 13 20 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_20_9 : PLift (rest 13 20 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_20 : Rows 13 20 21 := single (bind c_13_20_0.down (bind c_13_20_1.down (bind c_13_20_2.down (bind c_13_20_3.down (bind c_13_20_4.down (bind c_13_20_5.down (bind c_13_20_6.down (bind c_13_20_7.down (bind c_13_20_8.down c_13_20_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_0 : PLift (cut 13 30 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_1 : PLift (cut 13 30 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_2 : PLift (cut 13 30 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_3 : PLift (cut 13 30 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_4 : PLift (cut 13 30 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_5 : PLift (cut 13 30 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_6 : PLift (cut 13 30 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_7 : PLift (cut 13 30 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_8 : PLift (cut 13 30 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_9 : PLift (cut 13 30 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_10 : PLift (cut 13 30 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_11 : PLift (cut 13 30 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_30_12 : PLift (rest 13 30 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_30 : Rows 13 30 31 := single (bind c_13_30_0.down (bind c_13_30_1.down (bind c_13_30_2.down (bind c_13_30_3.down (bind c_13_30_4.down (bind c_13_30_5.down (bind c_13_30_6.down (bind c_13_30_7.down (bind c_13_30_8.down (bind c_13_30_9.down (bind c_13_30_10.down (bind c_13_30_11.down c_13_30_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_61_0 : PLift (cut 13 61 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_61_1 : PLift (cut 13 61 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_61_2 : PLift (cut 13 61 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_61_3 : PLift (cut 13 61 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_61_4 : PLift (cut 13 61 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_61_5 : PLift (cut 13 61 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_61_6 : PLift (rest 13 61 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_61 : Rows 13 61 62 := single (bind c_13_61_0.down (bind c_13_61_1.down (bind c_13_61_2.down (bind c_13_61_3.down (bind c_13_61_4.down (bind c_13_61_5.down c_13_61_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_0 : PLift (cut 13 64 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_1 : PLift (cut 13 64 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_2 : PLift (cut 13 64 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_3 : PLift (cut 13 64 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_4 : PLift (cut 13 64 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_5 : PLift (cut 13 64 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_6 : PLift (cut 13 64 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_64_7 : PLift (rest 13 64 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_64 : Rows 13 64 65 := single (bind c_13_64_0.down (bind c_13_64_1.down (bind c_13_64_2.down (bind c_13_64_3.down (bind c_13_64_4.down (bind c_13_64_5.down (bind c_13_64_6.down c_13_64_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_80_0 : PLift (cut 13 80 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_80_1 : PLift (rest 13 80 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_80 : Rows 13 80 81 := single (bind c_13_80_0.down c_13_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_11_0 : PLift (cut 14 11 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_11_1 : PLift (cut 14 11 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_11_2 : PLift (cut 14 11 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_11_3 : PLift (rest 14 11 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_11 : Rows 14 11 12 := single (bind c_14_11_0.down (bind c_14_11_1.down (bind c_14_11_2.down c_14_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_16_0 : PLift (cut 14 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_16_1 : PLift (cut 14 16 12 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_16_2 : PLift (cut 14 16 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_16_3 : PLift (cut 14 16 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_16_4 : PLift (rest 14 16 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_16 : Rows 14 16 17 := single (bind c_14_16_0.down (bind c_14_16_1.down (bind c_14_16_2.down (bind c_14_16_3.down c_14_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_17_0 : PLift (cut 14 17 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_17_1 : PLift (cut 14 17 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_17_2 : PLift (cut 14 17 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_17_3 : PLift (cut 14 17 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_17_4 : PLift (rest 14 17 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_17 : Rows 14 17 18 := single (bind c_14_17_0.down (bind c_14_17_1.down (bind c_14_17_2.down (bind c_14_17_3.down c_14_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_22 : PLift (many 14 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_22 : Rows 14 22 23 := block c_14_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_52_0 : PLift (cut 14 52 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_52_1 : PLift (cut 14 52 3 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_52_2 : PLift (cut 14 52 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_52_3 : PLift (cut 14 52 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_52_4 : PLift (rest 14 52 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_52 : Rows 14 52 53 := single (bind c_14_52_0.down (bind c_14_52_1.down (bind c_14_52_2.down (bind c_14_52_3.down c_14_52_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_65_0 : PLift (cut 14 65 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_65_1 : PLift (rest 14 65 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_65 : Rows 14 65 66 := single (bind c_14_65_0.down c_14_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_75 : PLift (many 14 75 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_75 : Rows 14 75 78 := block c_14_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_0 : PLift (cut 15 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_1 : PLift (cut 15 13 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_2 : PLift (cut 15 13 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_3 : PLift (cut 15 13 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_4 : PLift (cut 15 13 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_5 : PLift (cut 15 13 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_6 : PLift (cut 15 13 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_13_7 : PLift (rest 15 13 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_13 : Rows 15 13 14 := single (bind c_15_13_0.down (bind c_15_13_1.down (bind c_15_13_2.down (bind c_15_13_3.down (bind c_15_13_4.down (bind c_15_13_5.down (bind c_15_13_6.down c_15_13_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_22 : PLift (many 15 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_22 : Rows 15 22 23 := block c_15_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_28_0 : PLift (cut 15 28 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_28_1 : PLift (cut 15 28 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_28_2 : PLift (cut 15 28 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_28_3 : PLift (rest 15 28 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_28 : Rows 15 28 29 := single (bind c_15_28_0.down (bind c_15_28_1.down (bind c_15_28_2.down c_15_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_30 : PLift (many 15 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_30 : Rows 15 30 31 := block c_15_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_68 : PLift (many 15 68 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_68 : Rows 15 68 76 := block c_15_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_31_0 : PLift (cut 16 31 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_31_1 : PLift (cut 16 31 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_31_2 : PLift (cut 16 31 19 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_31_3 : PLift (cut 16 31 30 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_31_4 : PLift (rest 16 31 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_31 : Rows 16 31 32 := single (bind c_16_31_0.down (bind c_16_31_1.down (bind c_16_31_2.down (bind c_16_31_3.down c_16_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_37_0 : PLift (cut 16 37 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_37_1 : PLift (rest 16 37 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_37 : Rows 16 37 38 := single (bind c_16_37_0.down c_16_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_48_0 : PLift (cut 16 48 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_48_1 : PLift (cut 16 48 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_48_2 : PLift (cut 16 48 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_48_3 : PLift (cut 16 48 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_48_4 : PLift (rest 16 48 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_48 : Rows 16 48 49 := single (bind c_16_48_0.down (bind c_16_48_1.down (bind c_16_48_2.down (bind c_16_48_3.down c_16_48_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_66 : PLift (many 16 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_66 : Rows 16 66 67 := block c_16_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_25_0 : PLift (cut 17 25 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_25_1 : PLift (cut 17 25 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_25_2 : PLift (cut 17 25 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_25_3 : PLift (rest 17 25 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_25 : Rows 17 25 26 := single (bind c_17_25_0.down (bind c_17_25_1.down (bind c_17_25_2.down c_17_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_26_0 : PLift (cut 17 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_26_1 : PLift (cut 17 26 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_26_2 : PLift (cut 17 26 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_26_3 : PLift (cut 17 26 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_26_4 : PLift (cut 17 26 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_26_5 : PLift (rest 17 26 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_26 : Rows 17 26 27 := single (bind c_17_26_0.down (bind c_17_26_1.down (bind c_17_26_2.down (bind c_17_26_3.down (bind c_17_26_4.down c_17_26_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_33 : PLift (many 17 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_33 : Rows 17 33 34 := block c_17_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_60_0 : PLift (cut 17 60 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_60_1 : PLift (cut 17 60 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_60_2 : PLift (cut 17 60 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_60_3 : PLift (rest 17 60 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_60 : Rows 17 60 61 := single (bind c_17_60_0.down (bind c_17_60_1.down (bind c_17_60_2.down c_17_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_80 : PLift (many 17 80 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_80 : Rows 17 80 84 := block c_17_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_101 : PLift (many 17 101 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_101 : Rows 17 101 103 := block c_17_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_105_0 : PLift (cut 17 105 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_105_1 : PLift (rest 17 105 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_105 : Rows 17 105 106 := single (bind c_17_105_0.down c_17_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_32_0 : PLift (cut 18 32 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_32_1 : PLift (cut 18 32 16 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_32_2 : PLift (rest 18 32 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_32 : Rows 18 32 33 := single (bind c_18_32_0.down (bind c_18_32_1.down c_18_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_3_0 : PLift (cut 19 3 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_3_1 : PLift (cut 19 3 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_3_2 : PLift (cut 19 3 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_3_3 : PLift (cut 19 3 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_3_4 : PLift (cut 19 3 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_3_5 : PLift (cut 19 3 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_3_6 : PLift (rest 19 3 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_3 : Rows 19 3 4 := single (bind c_19_3_0.down (bind c_19_3_1.down (bind c_19_3_2.down (bind c_19_3_3.down (bind c_19_3_4.down (bind c_19_3_5.down c_19_3_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_9 : PLift (many 19 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_9 : Rows 19 9 10 := block c_19_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_18 : PLift (many 19 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_18 : Rows 19 18 19 := block c_19_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_0 : PLift (cut 19 28 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_1 : PLift (cut 19 28 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_2 : PLift (cut 19 28 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_3 : PLift (cut 19 28 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_4 : PLift (cut 19 28 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_5 : PLift (cut 19 28 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_6 : PLift (cut 19 28 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_28_7 : PLift (rest 19 28 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_28 : Rows 19 28 29 := single (bind c_19_28_0.down (bind c_19_28_1.down (bind c_19_28_2.down (bind c_19_28_3.down (bind c_19_28_4.down (bind c_19_28_5.down (bind c_19_28_6.down c_19_28_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_64_0 : PLift (cut 19 64 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_64_1 : PLift (cut 19 64 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_64_2 : PLift (cut 19 64 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_64_3 : PLift (rest 19 64 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_64 : Rows 19 64 65 := single (bind c_19_64_0.down (bind c_19_64_1.down (bind c_19_64_2.down c_19_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_66_0 : PLift (cut 19 66 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_66_1 : PLift (rest 19 66 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_66 : Rows 19 66 67 := single (bind c_19_66_0.down c_19_66_1.down)

end KThree.SupportBatch3
