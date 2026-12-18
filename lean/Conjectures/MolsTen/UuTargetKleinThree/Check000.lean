import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_7_0 : PLift (cut 0 7 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_7_1 : PLift (cut 0 7 19 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_7_2 : PLift (rest 0 7 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_7 : Rows 0 7 8 := single (bind c_0_7_0.down (bind c_0_7_1.down c_0_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_35 : PLift (many 0 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_35 : Rows 0 35 36 := block c_0_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_47_0 : PLift (cut 0 47 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_47_1 : PLift (cut 0 47 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_47_2 : PLift (rest 0 47 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_47 : Rows 0 47 48 := single (bind c_0_47_0.down (bind c_0_47_1.down c_0_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_21_0 : PLift (cut 1 21 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_21_1 : PLift (cut 1 21 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_21_2 : PLift (rest 1 21 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_21 : Rows 1 21 22 := single (bind c_1_21_0.down (bind c_1_21_1.down c_1_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_68_0 : PLift (cut 1 68 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_68_1 : PLift (rest 1 68 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_68 : Rows 1 68 69 := single (bind c_1_68_0.down c_1_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_69 : PLift (many 1 69 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_69 : Rows 1 69 70 := block c_1_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_25_0 : PLift (cut 2 25 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_25_1 : PLift (rest 2 25 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_25 : Rows 2 25 26 := single (bind c_2_25_0.down c_2_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_26_0 : PLift (cut 2 26 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_26_1 : PLift (cut 2 26 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_26_2 : PLift (cut 2 26 33 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_26_3 : PLift (rest 2 26 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_26 : Rows 2 26 27 := single (bind c_2_26_0.down (bind c_2_26_1.down (bind c_2_26_2.down c_2_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_44 : PLift (many 2 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_44 : Rows 2 44 45 := block c_2_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_52 : PLift (many 3 52 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_52 : Rows 3 52 54 := block c_3_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_69 : PLift (many 3 69 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_69 : Rows 3 69 71 := block c_3_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_73 : PLift (many 3 73 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_73 : Rows 3 73 76 := block c_3_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_24_0 : PLift (cut 4 24 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_24_1 : PLift (cut 4 24 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_24_2 : PLift (rest 4 24 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_24 : Rows 4 24 25 := single (bind c_4_24_0.down (bind c_4_24_1.down c_4_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_25 : PLift (many 4 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_25 : Rows 4 25 26 := block c_4_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_27_0 : PLift (cut 4 27 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_27_1 : PLift (cut 4 27 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_27_2 : PLift (rest 4 27 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_27 : Rows 4 27 28 := single (bind c_4_27_0.down (bind c_4_27_1.down c_4_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_31_0 : PLift (cut 4 31 0 44 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_31_1 : PLift (rest 4 31 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_31 : Rows 4 31 32 := single (bind c_4_31_0.down c_4_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_41_0 : PLift (cut 4 41 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_41_1 : PLift (rest 4 41 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_41 : Rows 4 41 42 := single (bind c_4_41_0.down c_4_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_46 : PLift (many 4 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_46 : Rows 4 46 47 := block c_4_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_49_0 : PLift (cut 4 49 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_49_1 : PLift (rest 4 49 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_49 : Rows 4 49 50 := single (bind c_4_49_0.down c_4_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_57_0 : PLift (cut 4 57 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_57_1 : PLift (cut 4 57 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_57_2 : PLift (rest 4 57 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_57 : Rows 4 57 58 := single (bind c_4_57_0.down (bind c_4_57_1.down c_4_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_64_0 : PLift (cut 4 64 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_64_1 : PLift (rest 4 64 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_64 : Rows 4 64 65 := single (bind c_4_64_0.down c_4_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_25_0 : PLift (cut 5 25 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_25_1 : PLift (rest 5 25 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_25 : Rows 5 25 26 := single (bind c_5_25_0.down c_5_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_30 : PLift (many 5 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_30 : Rows 5 30 31 := block c_5_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_42_0 : PLift (cut 5 42 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_42_1 : PLift (rest 5 42 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_42 : Rows 5 42 43 := single (bind c_5_42_0.down c_5_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_51 : PLift (many 5 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_51 : Rows 5 51 52 := block c_5_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_96 : PLift (many 5 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_96 : Rows 5 96 97 := block c_5_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_8_0 : PLift (cut 6 8 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_8_1 : PLift (rest 6 8 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_8 : Rows 6 8 9 := single (bind c_6_8_0.down c_6_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_18_0 : PLift (cut 6 18 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_18_1 : PLift (rest 6 18 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_18 : Rows 6 18 19 := single (bind c_6_18_0.down c_6_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_19 : PLift (many 6 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_19 : Rows 6 19 20 := block c_6_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_20_0 : PLift (cut 6 20 0 40 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_20_1 : PLift (rest 6 20 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_20 : Rows 6 20 21 := single (bind c_6_20_0.down c_6_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_27_0 : PLift (cut 6 27 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_27_1 : PLift (cut 6 27 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_27_2 : PLift (rest 6 27 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_27 : Rows 6 27 28 := single (bind c_6_27_0.down (bind c_6_27_1.down c_6_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_5_0 : PLift (cut 7 5 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_5_1 : PLift (cut 7 5 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_5_2 : PLift (cut 7 5 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_5_3 : PLift (cut 7 5 14 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_5_4 : PLift (rest 7 5 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_5 : Rows 7 5 6 := single (bind c_7_5_0.down (bind c_7_5_1.down (bind c_7_5_2.down (bind c_7_5_3.down c_7_5_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_25_0 : PLift (cut 7 25 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_25_1 : PLift (rest 7 25 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_25 : Rows 7 25 26 := single (bind c_7_25_0.down c_7_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_0 : PLift (cut 7 33 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_1 : PLift (cut 7 33 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_2 : PLift (cut 7 33 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_3 : PLift (cut 7 33 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_4 : PLift (cut 7 33 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_5 : PLift (cut 7 33 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_6 : PLift (cut 7 33 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_7 : PLift (cut 7 33 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_8 : PLift (cut 7 33 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_9 : PLift (cut 7 33 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_10 : PLift (cut 7 33 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_11 : PLift (cut 7 33 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_12 : PLift (cut 7 33 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_13 : PLift (cut 7 33 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_33_14 : PLift (rest 7 33 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_33 : Rows 7 33 34 := single (bind c_7_33_0.down (bind c_7_33_1.down (bind c_7_33_2.down (bind c_7_33_3.down (bind c_7_33_4.down (bind c_7_33_5.down (bind c_7_33_6.down (bind c_7_33_7.down (bind c_7_33_8.down (bind c_7_33_9.down (bind c_7_33_10.down (bind c_7_33_11.down (bind c_7_33_12.down (bind c_7_33_13.down c_7_33_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_38 : PLift (many 7 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_38 : Rows 7 38 39 := block c_7_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_47 : PLift (many 7 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_47 : Rows 7 47 48 := block c_7_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_63 : PLift (many 7 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_63 : Rows 7 63 64 := block c_7_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_84 : PLift (many 7 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_84 : Rows 7 84 85 := block c_7_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_86 : PLift (many 7 86 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_86 : Rows 7 86 87 := block c_7_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_6_0 : PLift (cut 8 6 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_6_1 : PLift (cut 8 6 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_6_2 : PLift (rest 8 6 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_6 : Rows 8 6 7 := single (bind c_8_6_0.down (bind c_8_6_1.down c_8_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_18_0 : PLift (cut 8 18 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_18_1 : PLift (cut 8 18 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_18_2 : PLift (cut 8 18 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_18_3 : PLift (cut 8 18 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_18_4 : PLift (rest 8 18 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_18 : Rows 8 18 19 := single (bind c_8_18_0.down (bind c_8_18_1.down (bind c_8_18_2.down (bind c_8_18_3.down c_8_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_24_0 : PLift (cut 8 24 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_24_1 : PLift (rest 8 24 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_24 : Rows 8 24 25 := single (bind c_8_24_0.down c_8_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_34 : PLift (many 8 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_34 : Rows 8 34 35 := block c_8_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_66_0 : PLift (cut 8 66 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_66_1 : PLift (cut 8 66 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_66_2 : PLift (cut 8 66 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_66_3 : PLift (cut 8 66 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_66_4 : PLift (cut 8 66 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_66_5 : PLift (cut 8 66 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_66_6 : PLift (rest 8 66 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_66 : Rows 8 66 67 := single (bind c_8_66_0.down (bind c_8_66_1.down (bind c_8_66_2.down (bind c_8_66_3.down (bind c_8_66_4.down (bind c_8_66_5.down c_8_66_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_6_0 : PLift (cut 9 6 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_6_1 : PLift (cut 9 6 37 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_6_2 : PLift (rest 9 6 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_6 : Rows 9 6 7 := single (bind c_9_6_0.down (bind c_9_6_1.down c_9_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_10_0 : PLift (cut 9 10 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_10_1 : PLift (cut 9 10 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_10_2 : PLift (cut 9 10 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_10_3 : PLift (cut 9 10 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_10_4 : PLift (cut 9 10 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_10_5 : PLift (rest 9 10 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_10 : Rows 9 10 11 := single (bind c_9_10_0.down (bind c_9_10_1.down (bind c_9_10_2.down (bind c_9_10_3.down (bind c_9_10_4.down c_9_10_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_16_0 : PLift (cut 9 16 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_16_1 : PLift (cut 9 16 25 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_16_2 : PLift (rest 9 16 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_16 : Rows 9 16 17 := single (bind c_9_16_0.down (bind c_9_16_1.down c_9_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_64_0 : PLift (cut 9 64 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_64_1 : PLift (rest 9 64 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_64 : Rows 9 64 65 := single (bind c_9_64_0.down c_9_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_84_0 : PLift (cut 9 84 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_84_1 : PLift (rest 9 84 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_84 : Rows 9 84 85 := single (bind c_9_84_0.down c_9_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_25_0 : PLift (cut 10 25 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_25_1 : PLift (rest 10 25 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_25 : Rows 10 25 26 := single (bind c_10_25_0.down c_10_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_30_0 : PLift (cut 10 30 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_30_1 : PLift (cut 10 30 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_30_2 : PLift (cut 10 30 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_30_3 : PLift (rest 10 30 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_30 : Rows 10 30 31 := single (bind c_10_30_0.down (bind c_10_30_1.down (bind c_10_30_2.down c_10_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_70 : PLift (many 10 70 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_70 : Rows 10 70 72 := block c_10_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_74 : PLift (many 10 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_74 : Rows 10 74 75 := block c_10_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_1_0 : PLift (cut 11 1 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_1_1 : PLift (rest 11 1 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_1 : Rows 11 1 2 := single (bind c_11_1_0.down c_11_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_18 : PLift (many 11 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_18 : Rows 11 18 19 := block c_11_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_20_0 : PLift (cut 11 20 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_20_1 : PLift (rest 11 20 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_20 : Rows 11 20 21 := single (bind c_11_20_0.down c_11_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_21 : PLift (many 11 21 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_21 : Rows 11 21 23 := block c_11_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_29_0 : PLift (cut 11 29 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_29_1 : PLift (rest 11 29 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_29 : Rows 11 29 30 := single (bind c_11_29_0.down c_11_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_33_0 : PLift (cut 11 33 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_33_1 : PLift (cut 11 33 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_33_2 : PLift (rest 11 33 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_33 : Rows 11 33 34 := single (bind c_11_33_0.down (bind c_11_33_1.down c_11_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_34_0 : PLift (cut 11 34 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_34_1 : PLift (rest 11 34 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_34 : Rows 11 34 35 := single (bind c_11_34_0.down c_11_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_35_0 : PLift (cut 11 35 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_35_1 : PLift (cut 11 35 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_35_2 : PLift (rest 11 35 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_35 : Rows 11 35 36 := single (bind c_11_35_0.down (bind c_11_35_1.down c_11_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_25 : PLift (many 12 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_25 : Rows 12 25 26 := block c_12_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_31_0 : PLift (cut 12 31 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_31_1 : PLift (rest 12 31 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_31 : Rows 12 31 32 := single (bind c_12_31_0.down c_12_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_54_0 : PLift (cut 12 54 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_54_1 : PLift (cut 12 54 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_54_2 : PLift (rest 12 54 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_54 : Rows 12 54 55 := single (bind c_12_54_0.down (bind c_12_54_1.down c_12_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_63_0 : PLift (cut 12 63 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_63_1 : PLift (rest 12 63 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_63 : Rows 12 63 64 := single (bind c_12_63_0.down c_12_63_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_69_0 : PLift (cut 12 69 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_69_1 : PLift (rest 12 69 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_69 : Rows 12 69 70 := single (bind c_12_69_0.down c_12_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_88 : PLift (many 12 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_88 : Rows 12 88 90 := block c_12_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_7_0 : PLift (cut 13 7 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_7_1 : PLift (cut 13 7 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_7_2 : PLift (cut 13 7 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_7_3 : PLift (cut 13 7 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_7_4 : PLift (cut 13 7 22 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_7_5 : PLift (cut 13 7 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_7_6 : PLift (rest 13 7 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_7 : Rows 13 7 8 := single (bind c_13_7_0.down (bind c_13_7_1.down (bind c_13_7_2.down (bind c_13_7_3.down (bind c_13_7_4.down (bind c_13_7_5.down c_13_7_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_47 : PLift (many 13 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_47 : Rows 13 47 48 := block c_13_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_51_0 : PLift (cut 13 51 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_51_1 : PLift (cut 13 51 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_51_2 : PLift (cut 13 51 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_51_3 : PLift (cut 13 51 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_51_4 : PLift (cut 13 51 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_51_5 : PLift (cut 13 51 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_51_6 : PLift (rest 13 51 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_51 : Rows 13 51 52 := single (bind c_13_51_0.down (bind c_13_51_1.down (bind c_13_51_2.down (bind c_13_51_3.down (bind c_13_51_4.down (bind c_13_51_5.down c_13_51_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_0 : PLift (cut 13 52 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_1 : PLift (cut 13 52 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_2 : PLift (cut 13 52 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_3 : PLift (cut 13 52 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_4 : PLift (cut 13 52 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_5 : PLift (cut 13 52 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_6 : PLift (cut 13 52 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_52_7 : PLift (rest 13 52 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_52 : Rows 13 52 53 := single (bind c_13_52_0.down (bind c_13_52_1.down (bind c_13_52_2.down (bind c_13_52_3.down (bind c_13_52_4.down (bind c_13_52_5.down (bind c_13_52_6.down c_13_52_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_55 : PLift (many 13 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_55 : Rows 13 55 56 := block c_13_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_58_0 : PLift (cut 13 58 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_58_1 : PLift (cut 13 58 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_58_2 : PLift (cut 13 58 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_58_3 : PLift (cut 13 58 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_58_4 : PLift (rest 13 58 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_58 : Rows 13 58 59 := single (bind c_13_58_0.down (bind c_13_58_1.down (bind c_13_58_2.down (bind c_13_58_3.down c_13_58_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_73 : PLift (many 13 73 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_73 : Rows 13 73 74 := block c_13_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_86_0 : PLift (cut 13 86 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_86_1 : PLift (cut 13 86 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_86_2 : PLift (rest 13 86 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_86 : Rows 13 86 87 := single (bind c_13_86_0.down (bind c_13_86_1.down c_13_86_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_0_0 : PLift (cut 14 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_0_1 : PLift (cut 14 0 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_0_2 : PLift (cut 14 0 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_0_3 : PLift (cut 14 0 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_0_4 : PLift (rest 14 0 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_0 : Rows 14 0 1 := single (bind c_14_0_0.down (bind c_14_0_1.down (bind c_14_0_2.down (bind c_14_0_3.down c_14_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_0 : PLift (cut 14 12 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_1 : PLift (cut 14 12 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_2 : PLift (cut 14 12 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_3 : PLift (cut 14 12 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_4 : PLift (cut 14 12 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_5 : PLift (cut 14 12 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_6 : PLift (cut 14 12 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_12_7 : PLift (rest 14 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_12 : Rows 14 12 13 := single (bind c_14_12_0.down (bind c_14_12_1.down (bind c_14_12_2.down (bind c_14_12_3.down (bind c_14_12_4.down (bind c_14_12_5.down (bind c_14_12_6.down c_14_12_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_32_0 : PLift (cut 14 32 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_32_1 : PLift (cut 14 32 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_32_2 : PLift (cut 14 32 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_32_3 : PLift (cut 14 32 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_32_4 : PLift (cut 14 32 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_32_5 : PLift (cut 14 32 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_32_6 : PLift (rest 14 32 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_32 : Rows 14 32 33 := single (bind c_14_32_0.down (bind c_14_32_1.down (bind c_14_32_2.down (bind c_14_32_3.down (bind c_14_32_4.down (bind c_14_32_5.down c_14_32_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_9 : PLift (many 15 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_9 : Rows 15 9 10 := block c_15_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_41 : PLift (many 15 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_41 : Rows 15 41 42 := block c_15_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_55_0 : PLift (cut 15 55 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_55_1 : PLift (cut 15 55 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_55_2 : PLift (rest 15 55 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_55 : Rows 15 55 56 := single (bind c_15_55_0.down (bind c_15_55_1.down c_15_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_1 : PLift (many 16 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_1 : Rows 16 1 2 := block c_16_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_4_0 : PLift (cut 16 4 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_4_1 : PLift (rest 16 4 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_4 : Rows 16 4 5 := single (bind c_16_4_0.down c_16_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_5 : PLift (many 16 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_5 : Rows 16 5 6 := block c_16_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_8 : PLift (many 16 8 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_8 : Rows 16 8 10 := block c_16_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_10 : PLift (many 16 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_10 : Rows 16 10 11 := block c_16_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_34_0 : PLift (cut 16 34 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_34_1 : PLift (cut 16 34 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_34_2 : PLift (cut 16 34 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_34_3 : PLift (cut 16 34 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_34_4 : PLift (cut 16 34 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_34_5 : PLift (rest 16 34 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_34 : Rows 16 34 35 := single (bind c_16_34_0.down (bind c_16_34_1.down (bind c_16_34_2.down (bind c_16_34_3.down (bind c_16_34_4.down c_16_34_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_55_0 : PLift (cut 16 55 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_55_1 : PLift (cut 16 55 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_55_2 : PLift (cut 16 55 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_55_3 : PLift (cut 16 55 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_55_4 : PLift (rest 16 55 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_55 : Rows 16 55 56 := single (bind c_16_55_0.down (bind c_16_55_1.down (bind c_16_55_2.down (bind c_16_55_3.down c_16_55_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_56_0 : PLift (cut 16 56 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_56_1 : PLift (cut 16 56 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_56_2 : PLift (cut 16 56 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_56_3 : PLift (cut 16 56 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_56_4 : PLift (rest 16 56 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_56 : Rows 16 56 57 := single (bind c_16_56_0.down (bind c_16_56_1.down (bind c_16_56_2.down (bind c_16_56_3.down c_16_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_60_0 : PLift (cut 16 60 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_60_1 : PLift (rest 16 60 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_60 : Rows 16 60 61 := single (bind c_16_60_0.down c_16_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_61_0 : PLift (cut 16 61 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_61_1 : PLift (cut 16 61 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_61_2 : PLift (cut 16 61 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_61_3 : PLift (cut 16 61 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_61_4 : PLift (cut 16 61 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_61_5 : PLift (rest 16 61 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_61 : Rows 16 61 62 := single (bind c_16_61_0.down (bind c_16_61_1.down (bind c_16_61_2.down (bind c_16_61_3.down (bind c_16_61_4.down c_16_61_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_64_0 : PLift (cut 16 64 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_64_1 : PLift (rest 16 64 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_64 : Rows 16 64 65 := single (bind c_16_64_0.down c_16_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_73 : PLift (many 16 73 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_73 : Rows 16 73 74 := block c_16_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_98 : PLift (many 16 98 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_98 : Rows 16 98 101 := block c_16_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_7_0 : PLift (cut 17 7 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_7_1 : PLift (cut 17 7 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_7_2 : PLift (cut 17 7 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_7_3 : PLift (cut 17 7 21 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_7_4 : PLift (rest 17 7 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_7 : Rows 17 7 8 := single (bind c_17_7_0.down (bind c_17_7_1.down (bind c_17_7_2.down (bind c_17_7_3.down c_17_7_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_9 : PLift (many 17 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_9 : Rows 17 9 10 := block c_17_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_14 : PLift (many 17 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_14 : Rows 17 14 15 := block c_17_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_43_0 : PLift (cut 17 43 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_43_1 : PLift (rest 17 43 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_43 : Rows 17 43 44 := single (bind c_17_43_0.down c_17_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_44 : PLift (many 17 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_44 : Rows 17 44 45 := block c_17_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_45_0 : PLift (cut 17 45 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_45_1 : PLift (cut 17 45 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_45_2 : PLift (cut 17 45 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_45_3 : PLift (rest 17 45 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_45 : Rows 17 45 46 := single (bind c_17_45_0.down (bind c_17_45_1.down (bind c_17_45_2.down c_17_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_89_0 : PLift (cut 17 89 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_89_1 : PLift (cut 17 89 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_89_2 : PLift (rest 17 89 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_89 : Rows 17 89 90 := single (bind c_17_89_0.down (bind c_17_89_1.down c_17_89_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_91_0 : PLift (cut 17 91 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_91_1 : PLift (rest 17 91 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_91 : Rows 17 91 92 := single (bind c_17_91_0.down c_17_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_96 : PLift (many 17 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_96 : Rows 17 96 97 := block c_17_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_0_0 : PLift (cut 18 0 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_0_1 : PLift (cut 18 0 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_0_2 : PLift (cut 18 0 20 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_0_3 : PLift (rest 18 0 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_0 : Rows 18 0 1 := single (bind c_18_0_0.down (bind c_18_0_1.down (bind c_18_0_2.down c_18_0_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_18_0 : PLift (cut 18 18 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_18_1 : PLift (cut 18 18 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_18_2 : PLift (cut 18 18 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_18_3 : PLift (cut 18 18 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_18_4 : PLift (rest 18 18 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_18 : Rows 18 18 19 := single (bind c_18_18_0.down (bind c_18_18_1.down (bind c_18_18_2.down (bind c_18_18_3.down c_18_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_20_0 : PLift (cut 18 20 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_20_1 : PLift (rest 18 20 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_20 : Rows 18 20 21 := single (bind c_18_20_0.down c_18_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_23_0 : PLift (cut 18 23 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_23_1 : PLift (cut 18 23 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_23_2 : PLift (cut 18 23 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_23_3 : PLift (rest 18 23 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_23 : Rows 18 23 24 := single (bind c_18_23_0.down (bind c_18_23_1.down (bind c_18_23_2.down c_18_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_45 : PLift (many 18 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_45 : Rows 18 45 46 := block c_18_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_91 : PLift (many 18 91 10 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_91 : Rows 18 91 101 := block c_18_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_11_0 : PLift (cut 19 11 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_11_1 : PLift (rest 19 11 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_11 : Rows 19 11 12 := single (bind c_19_11_0.down c_19_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_16_0 : PLift (cut 19 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_16_1 : PLift (cut 19 16 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_16_2 : PLift (cut 19 16 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_16_3 : PLift (rest 19 16 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_16 : Rows 19 16 17 := single (bind c_19_16_0.down (bind c_19_16_1.down (bind c_19_16_2.down c_19_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_35 : PLift (many 19 35 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_35 : Rows 19 35 39 := block c_19_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_68_0 : PLift (cut 19 68 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_68_1 : PLift (rest 19 68 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_68 : Rows 19 68 69 := single (bind c_19_68_0.down c_19_68_1.down)

end KThree.SupportBatch3
