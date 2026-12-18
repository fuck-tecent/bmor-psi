import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_7_0 : PLift (cut 20 7 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_7_1 : PLift (rest 20 7 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_7 : Rows 20 7 8 := single (bind c_20_7_0.down c_20_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_19_0 : PLift (cut 20 19 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_19_1 : PLift (rest 20 19 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_19 : Rows 20 19 20 := single (bind c_20_19_0.down c_20_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_21 : PLift (many 20 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_21 : Rows 20 21 22 := block c_20_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_27_0 : PLift (cut 20 27 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_27_1 : PLift (rest 20 27 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_27 : Rows 20 27 28 := single (bind c_20_27_0.down c_20_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_101 : PLift (many 20 101 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_101 : Rows 20 101 140 := block c_20_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_10_0 : PLift (cut 21 10 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_10_1 : PLift (cut 21 10 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_10_2 : PLift (cut 21 10 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_10_3 : PLift (cut 21 10 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_10_4 : PLift (rest 21 10 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_10 : Rows 21 10 11 := single (bind c_21_10_0.down (bind c_21_10_1.down (bind c_21_10_2.down (bind c_21_10_3.down c_21_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_16_0 : PLift (cut 21 16 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_16_1 : PLift (cut 21 16 8 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_16_2 : PLift (rest 21 16 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_16 : Rows 21 16 17 := single (bind c_21_16_0.down (bind c_21_16_1.down c_21_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_20_0 : PLift (cut 21 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_20_1 : PLift (cut 21 20 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_20_2 : PLift (cut 21 20 17 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_20_3 : PLift (cut 21 20 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_20_4 : PLift (cut 21 20 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_20_5 : PLift (rest 21 20 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_20 : Rows 21 20 21 := single (bind c_21_20_0.down (bind c_21_20_1.down (bind c_21_20_2.down (bind c_21_20_3.down (bind c_21_20_4.down c_21_20_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_21_0 : PLift (cut 21 21 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_21_1 : PLift (rest 21 21 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_21 : Rows 21 21 22 := single (bind c_21_21_0.down c_21_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_49 : PLift (many 21 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_49 : Rows 21 49 50 := block c_21_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_65_0 : PLift (cut 21 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_65_1 : PLift (cut 21 65 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_65_2 : PLift (rest 21 65 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_65 : Rows 21 65 66 := single (bind c_21_65_0.down (bind c_21_65_1.down c_21_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_78 : PLift (many 21 78 74 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_78 : Rows 21 78 152 := block c_21_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_8_0 : PLift (cut 22 8 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_8_1 : PLift (rest 22 8 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_8 : Rows 22 8 9 := single (bind c_22_8_0.down c_22_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_58 : PLift (many 22 58 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_58 : Rows 22 58 61 := block c_22_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_15_0 : PLift (cut 23 15 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_15_1 : PLift (cut 23 15 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_15_2 : PLift (cut 23 15 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_15_3 : PLift (rest 23 15 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_15 : Rows 23 15 16 := single (bind c_23_15_0.down (bind c_23_15_1.down (bind c_23_15_2.down c_23_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_27_0 : PLift (cut 23 27 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_27_1 : PLift (cut 23 27 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_27_2 : PLift (rest 23 27 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_27 : Rows 23 27 28 := single (bind c_23_27_0.down (bind c_23_27_1.down c_23_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_36_0 : PLift (cut 23 36 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_36_1 : PLift (cut 23 36 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_36_2 : PLift (rest 23 36 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_36 : Rows 23 36 37 := single (bind c_23_36_0.down (bind c_23_36_1.down c_23_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_77_0 : PLift (cut 23 77 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_77_1 : PLift (rest 23 77 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_77 : Rows 23 77 78 := single (bind c_23_77_0.down c_23_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_0 : PLift (many 24 0 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_0 : Rows 24 0 3 := block c_24_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_51 : PLift (many 24 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_51 : Rows 24 51 52 := block c_24_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_56 : PLift (many 24 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_56 : Rows 24 56 57 := block c_24_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_57_0 : PLift (cut 24 57 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_57_1 : PLift (rest 24 57 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_57 : Rows 24 57 58 := single (bind c_24_57_0.down c_24_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_61 : PLift (many 24 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_61 : Rows 24 61 62 := block c_24_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_32_0 : PLift (cut 25 32 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_32_1 : PLift (cut 25 32 23 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_32_2 : PLift (rest 25 32 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_32 : Rows 25 32 33 := single (bind c_25_32_0.down (bind c_25_32_1.down c_25_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_36_0 : PLift (cut 25 36 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_36_1 : PLift (cut 25 36 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_36_2 : PLift (cut 25 36 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_36_3 : PLift (cut 25 36 18 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_36_4 : PLift (cut 25 36 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_36_5 : PLift (rest 25 36 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_36 : Rows 25 36 37 := single (bind c_25_36_0.down (bind c_25_36_1.down (bind c_25_36_2.down (bind c_25_36_3.down (bind c_25_36_4.down c_25_36_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_43_0 : PLift (cut 25 43 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_43_1 : PLift (cut 25 43 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_43_2 : PLift (cut 25 43 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_43_3 : PLift (rest 25 43 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_43 : Rows 25 43 44 := single (bind c_25_43_0.down (bind c_25_43_1.down (bind c_25_43_2.down c_25_43_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_75_0 : PLift (cut 25 75 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_75_1 : PLift (rest 25 75 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_75 : Rows 25 75 76 := single (bind c_25_75_0.down c_25_75_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_4_0 : PLift (cut 26 4 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_4_1 : PLift (cut 26 4 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_4_2 : PLift (rest 26 4 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_4 : Rows 26 4 5 := single (bind c_26_4_0.down (bind c_26_4_1.down c_26_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_11_0 : PLift (cut 26 11 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_11_1 : PLift (cut 26 11 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_11_2 : PLift (cut 26 11 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_11_3 : PLift (cut 26 11 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_11_4 : PLift (rest 26 11 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_11 : Rows 26 11 12 := single (bind c_26_11_0.down (bind c_26_11_1.down (bind c_26_11_2.down (bind c_26_11_3.down c_26_11_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_43 : PLift (many 26 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_43 : Rows 26 43 44 := block c_26_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_77_0 : PLift (cut 26 77 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_77_1 : PLift (rest 26 77 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_77 : Rows 26 77 78 := single (bind c_26_77_0.down c_26_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_13_0 : PLift (cut 27 13 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_13_1 : PLift (cut 27 13 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_13_2 : PLift (cut 27 13 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_13_3 : PLift (rest 27 13 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_13 : Rows 27 13 14 := single (bind c_27_13_0.down (bind c_27_13_1.down (bind c_27_13_2.down c_27_13_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_14_0 : PLift (cut 27 14 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_14_1 : PLift (rest 27 14 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_14 : Rows 27 14 15 := single (bind c_27_14_0.down c_27_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_35_0 : PLift (cut 27 35 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_35_1 : PLift (cut 27 35 20 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_35_2 : PLift (rest 27 35 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_35 : Rows 27 35 36 := single (bind c_27_35_0.down (bind c_27_35_1.down c_27_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_46 : PLift (many 27 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_46 : Rows 27 46 47 := block c_27_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_64_0 : PLift (cut 27 64 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_64_1 : PLift (cut 27 64 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_64_2 : PLift (cut 27 64 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_64_3 : PLift (rest 27 64 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_64 : Rows 27 64 65 := single (bind c_27_64_0.down (bind c_27_64_1.down (bind c_27_64_2.down c_27_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_95 : PLift (many 27 95 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_95 : Rows 27 95 99 := block c_27_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_108 : PLift (many 27 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_108 : Rows 27 108 109 := block c_27_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_26_0 : PLift (cut 28 26 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_26_1 : PLift (cut 28 26 16 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_26_2 : PLift (rest 28 26 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_26 : Rows 28 26 27 := single (bind c_28_26_0.down (bind c_28_26_1.down c_28_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_27_0 : PLift (cut 28 27 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_27_1 : PLift (cut 28 27 11 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_27_2 : PLift (cut 28 27 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_27_3 : PLift (rest 28 27 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_27 : Rows 28 27 28 := single (bind c_28_27_0.down (bind c_28_27_1.down (bind c_28_27_2.down c_28_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_39_0 : PLift (cut 28 39 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_39_1 : PLift (cut 28 39 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_39_2 : PLift (cut 28 39 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_39_3 : PLift (cut 28 39 28 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_39_4 : PLift (cut 28 39 40 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_39_5 : PLift (cut 28 39 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_39_6 : PLift (rest 28 39 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_39 : Rows 28 39 40 := single (bind c_28_39_0.down (bind c_28_39_1.down (bind c_28_39_2.down (bind c_28_39_3.down (bind c_28_39_4.down (bind c_28_39_5.down c_28_39_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_40_0 : PLift (cut 28 40 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_40_1 : PLift (cut 28 40 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_40_2 : PLift (rest 28 40 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_40 : Rows 28 40 41 := single (bind c_28_40_0.down (bind c_28_40_1.down c_28_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_42 : PLift (many 28 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_42 : Rows 28 42 43 := block c_28_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_49 : PLift (many 28 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_49 : Rows 28 49 50 := block c_28_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_66_0 : PLift (cut 28 66 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_66_1 : PLift (cut 28 66 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_66_2 : PLift (cut 28 66 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_66_3 : PLift (rest 28 66 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_66 : Rows 28 66 67 := single (bind c_28_66_0.down (bind c_28_66_1.down (bind c_28_66_2.down c_28_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_70_0 : PLift (cut 28 70 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_70_1 : PLift (cut 28 70 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_70_2 : PLift (cut 28 70 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_70_3 : PLift (cut 28 70 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_70_4 : PLift (rest 28 70 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_70 : Rows 28 70 71 := single (bind c_28_70_0.down (bind c_28_70_1.down (bind c_28_70_2.down (bind c_28_70_3.down c_28_70_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_106 : PLift (many 28 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_106 : Rows 28 106 107 := block c_28_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_109 : PLift (many 28 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_109 : Rows 28 109 110 := block c_28_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_3_0 : PLift (cut 29 3 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_3_1 : PLift (cut 29 3 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_3_2 : PLift (rest 29 3 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_3 : Rows 29 3 4 := single (bind c_29_3_0.down (bind c_29_3_1.down c_29_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_30_0 : PLift (cut 29 30 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_30_1 : PLift (cut 29 30 25 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_30_2 : PLift (cut 29 30 41 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_30_3 : PLift (rest 29 30 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_30 : Rows 29 30 31 := single (bind c_29_30_0.down (bind c_29_30_1.down (bind c_29_30_2.down c_29_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_33_0 : PLift (cut 29 33 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_33_1 : PLift (cut 29 33 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_33_2 : PLift (cut 29 33 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_33_3 : PLift (cut 29 33 29 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_33_4 : PLift (rest 29 33 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_33 : Rows 29 33 34 := single (bind c_29_33_0.down (bind c_29_33_1.down (bind c_29_33_2.down (bind c_29_33_3.down c_29_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_54_0 : PLift (cut 29 54 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_54_1 : PLift (rest 29 54 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_54 : Rows 29 54 55 := single (bind c_29_54_0.down c_29_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_62_0 : PLift (cut 29 62 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_62_1 : PLift (rest 29 62 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_62 : Rows 29 62 63 := single (bind c_29_62_0.down c_29_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_64_0 : PLift (cut 29 64 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_64_1 : PLift (cut 29 64 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_64_2 : PLift (cut 29 64 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_64_3 : PLift (rest 29 64 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_64 : Rows 29 64 65 := single (bind c_29_64_0.down (bind c_29_64_1.down (bind c_29_64_2.down c_29_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_83 : PLift (many 29 83 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_83 : Rows 29 83 85 := block c_29_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_85 : PLift (many 29 85 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_85 : Rows 29 85 89 := block c_29_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_92 : PLift (many 29 92 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_92 : Rows 29 92 94 := block c_29_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_102 : PLift (many 29 102 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_102 : Rows 29 102 104 := block c_29_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_7_0 : PLift (cut 30 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_7_1 : PLift (cut 30 7 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_7_2 : PLift (cut 30 7 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_7_3 : PLift (cut 30 7 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_7_4 : PLift (cut 30 7 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_7_5 : PLift (cut 30 7 32 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_7_6 : PLift (rest 30 7 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_7 : Rows 30 7 8 := single (bind c_30_7_0.down (bind c_30_7_1.down (bind c_30_7_2.down (bind c_30_7_3.down (bind c_30_7_4.down (bind c_30_7_5.down c_30_7_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_23_0 : PLift (cut 30 23 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_23_1 : PLift (cut 30 23 14 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_23_2 : PLift (cut 30 23 33 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_23_3 : PLift (rest 30 23 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_23 : Rows 30 23 24 := single (bind c_30_23_0.down (bind c_30_23_1.down (bind c_30_23_2.down c_30_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_38_0 : PLift (cut 30 38 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_38_1 : PLift (cut 30 38 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_38_2 : PLift (rest 30 38 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_38 : Rows 30 38 39 := single (bind c_30_38_0.down (bind c_30_38_1.down c_30_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_46_0 : PLift (cut 30 46 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_46_1 : PLift (cut 30 46 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_46_2 : PLift (cut 30 46 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_46_3 : PLift (cut 30 46 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_46_4 : PLift (cut 30 46 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_46_5 : PLift (cut 30 46 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_46_6 : PLift (rest 30 46 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_46 : Rows 30 46 47 := single (bind c_30_46_0.down (bind c_30_46_1.down (bind c_30_46_2.down (bind c_30_46_3.down (bind c_30_46_4.down (bind c_30_46_5.down c_30_46_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_76_0 : PLift (cut 30 76 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_76_1 : PLift (rest 30 76 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_76 : Rows 30 76 77 := single (bind c_30_76_0.down c_30_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_86_0 : PLift (cut 30 86 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_86_1 : PLift (rest 30 86 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_86 : Rows 30 86 87 := single (bind c_30_86_0.down c_30_86_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_100_0 : PLift (cut 30 100 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_100_1 : PLift (rest 30 100 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_100 : Rows 30 100 101 := single (bind c_30_100_0.down c_30_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_109_0 : PLift (cut 30 109 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_109_1 : PLift (rest 30 109 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_109 : Rows 30 109 110 := single (bind c_30_109_0.down c_30_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_25_0 : PLift (cut 31 25 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_25_1 : PLift (cut 31 25 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_25_2 : PLift (cut 31 25 10 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_25_3 : PLift (rest 31 25 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_25 : Rows 31 25 26 := single (bind c_31_25_0.down (bind c_31_25_1.down (bind c_31_25_2.down c_31_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_28_0 : PLift (cut 31 28 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_28_1 : PLift (cut 31 28 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_28_2 : PLift (cut 31 28 16 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_28_3 : PLift (rest 31 28 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_28 : Rows 31 28 29 := single (bind c_31_28_0.down (bind c_31_28_1.down (bind c_31_28_2.down c_31_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_31_0 : PLift (cut 31 31 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_31_1 : PLift (cut 31 31 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_31_2 : PLift (cut 31 31 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_31_3 : PLift (cut 31 31 30 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_31_4 : PLift (rest 31 31 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_31 : Rows 31 31 32 := single (bind c_31_31_0.down (bind c_31_31_1.down (bind c_31_31_2.down (bind c_31_31_3.down c_31_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_0 : PLift (cut 31 33 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_1 : PLift (cut 31 33 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_2 : PLift (cut 31 33 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_3 : PLift (cut 31 33 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_4 : PLift (cut 31 33 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_5 : PLift (cut 31 33 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_6 : PLift (cut 31 33 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_7 : PLift (cut 31 33 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_33_8 : PLift (rest 31 33 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_33 : Rows 31 33 34 := single (bind c_31_33_0.down (bind c_31_33_1.down (bind c_31_33_2.down (bind c_31_33_3.down (bind c_31_33_4.down (bind c_31_33_5.down (bind c_31_33_6.down (bind c_31_33_7.down c_31_33_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_51_0 : PLift (cut 31 51 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_51_1 : PLift (cut 31 51 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_51_2 : PLift (cut 31 51 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_51_3 : PLift (cut 31 51 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_51_4 : PLift (rest 31 51 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_51 : Rows 31 51 52 := single (bind c_31_51_0.down (bind c_31_51_1.down (bind c_31_51_2.down (bind c_31_51_3.down c_31_51_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_0 : PLift (cut 31 54 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_1 : PLift (cut 31 54 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_2 : PLift (cut 31 54 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_3 : PLift (cut 31 54 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_4 : PLift (cut 31 54 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_5 : PLift (cut 31 54 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_6 : PLift (cut 31 54 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_54_7 : PLift (rest 31 54 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_54 : Rows 31 54 55 := single (bind c_31_54_0.down (bind c_31_54_1.down (bind c_31_54_2.down (bind c_31_54_3.down (bind c_31_54_4.down (bind c_31_54_5.down (bind c_31_54_6.down c_31_54_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_0 : PLift (cut 31 63 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_1 : PLift (cut 31 63 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_2 : PLift (cut 31 63 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_3 : PLift (cut 31 63 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_4 : PLift (cut 31 63 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_5 : PLift (cut 31 63 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_6 : PLift (cut 31 63 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_7 : PLift (cut 31 63 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_8 : PLift (cut 31 63 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_9 : PLift (cut 31 63 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_10 : PLift (cut 31 63 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_63_11 : PLift (rest 31 63 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_63 : Rows 31 63 64 := single (bind c_31_63_0.down (bind c_31_63_1.down (bind c_31_63_2.down (bind c_31_63_3.down (bind c_31_63_4.down (bind c_31_63_5.down (bind c_31_63_6.down (bind c_31_63_7.down (bind c_31_63_8.down (bind c_31_63_9.down (bind c_31_63_10.down c_31_63_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_68_0 : PLift (cut 31 68 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_68_1 : PLift (cut 31 68 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_68_2 : PLift (cut 31 68 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_68_3 : PLift (cut 31 68 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_68_4 : PLift (cut 31 68 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_68_5 : PLift (rest 31 68 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_68 : Rows 31 68 69 := single (bind c_31_68_0.down (bind c_31_68_1.down (bind c_31_68_2.down (bind c_31_68_3.down (bind c_31_68_4.down c_31_68_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_82 : PLift (many 31 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_82 : Rows 31 82 84 := block c_31_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_92_0 : PLift (cut 31 92 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_92_1 : PLift (rest 31 92 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_92 : Rows 31 92 93 := single (bind c_31_92_0.down c_31_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_96_0 : PLift (cut 31 96 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_96_1 : PLift (rest 31 96 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_96 : Rows 31 96 97 := single (bind c_31_96_0.down c_31_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_110_0 : PLift (cut 31 110 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_110_1 : PLift (rest 31 110 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_110 : Rows 31 110 111 := single (bind c_31_110_0.down c_31_110_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_16_0 : PLift (cut 32 16 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_16_1 : PLift (cut 32 16 25 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_16_2 : PLift (rest 32 16 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_16 : Rows 32 16 17 := single (bind c_32_16_0.down (bind c_32_16_1.down c_32_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_23_0 : PLift (cut 32 23 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_23_1 : PLift (rest 32 23 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_23 : Rows 32 23 24 := single (bind c_32_23_0.down c_32_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_24_0 : PLift (cut 32 24 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_24_1 : PLift (cut 32 24 23 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_24_2 : PLift (rest 32 24 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_24 : Rows 32 24 25 := single (bind c_32_24_0.down (bind c_32_24_1.down c_32_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_50 : PLift (many 32 50 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_50 : Rows 32 50 52 := block c_32_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_57_0 : PLift (cut 32 57 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_57_1 : PLift (rest 32 57 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_57 : Rows 32 57 58 := single (bind c_32_57_0.down c_32_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_73_0 : PLift (cut 32 73 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_73_1 : PLift (cut 32 73 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_73_2 : PLift (cut 32 73 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_73_3 : PLift (cut 32 73 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_73_4 : PLift (rest 32 73 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_73 : Rows 32 73 74 := single (bind c_32_73_0.down (bind c_32_73_1.down (bind c_32_73_2.down (bind c_32_73_3.down c_32_73_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_81_0 : PLift (cut 32 81 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_81_1 : PLift (cut 32 81 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_81_2 : PLift (rest 32 81 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_81 : Rows 32 81 82 := single (bind c_32_81_0.down (bind c_32_81_1.down c_32_81_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_93_0 : PLift (cut 32 93 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_93_1 : PLift (rest 32 93 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_93 : Rows 32 93 94 := single (bind c_32_93_0.down c_32_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_104_0 : PLift (cut 32 104 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_104_1 : PLift (rest 32 104 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_104 : Rows 32 104 105 := single (bind c_32_104_0.down c_32_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_114 : PLift (many 32 114 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_114 : Rows 32 114 150 := block c_32_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_15_0 : PLift (cut 33 15 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_15_1 : PLift (rest 33 15 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_15 : Rows 33 15 16 := single (bind c_33_15_0.down c_33_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_23_0 : PLift (cut 33 23 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_23_1 : PLift (cut 33 23 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_23_2 : PLift (cut 33 23 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_23_3 : PLift (cut 33 23 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_23_4 : PLift (cut 33 23 28 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_23_5 : PLift (rest 33 23 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_23 : Rows 33 23 24 := single (bind c_33_23_0.down (bind c_33_23_1.down (bind c_33_23_2.down (bind c_33_23_3.down (bind c_33_23_4.down c_33_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_27 : PLift (many 33 27 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_27 : Rows 33 27 28 := block c_33_27.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_63_0 : PLift (cut 33 63 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_63_1 : PLift (cut 33 63 18 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_63_2 : PLift (rest 33 63 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_63 : Rows 33 63 64 := single (bind c_33_63_0.down (bind c_33_63_1.down c_33_63_2.down))

end KThree.SupportBatch3
