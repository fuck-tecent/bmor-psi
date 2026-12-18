import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_18_0 : PLift (cut 94 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_18_1 : PLift (rest 94 18 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_18 : Rows 94 18 19 := single (bind c_94_18_0.down c_94_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_64_0 : PLift (cut 94 64 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_64_1 : PLift (cut 94 64 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_64_2 : PLift (rest 94 64 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_64 : Rows 94 64 65 := single (bind c_94_64_0.down (bind c_94_64_1.down c_94_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_67 : PLift (many 94 67 28 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_67 : Rows 94 67 95 := block c_94_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_21_0 : PLift (cut 95 21 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_21_1 : PLift (cut 95 21 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_21_2 : PLift (cut 95 21 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_21_3 : PLift (rest 95 21 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_21 : Rows 95 21 22 := single (bind c_95_21_0.down (bind c_95_21_1.down (bind c_95_21_2.down c_95_21_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_58_0 : PLift (cut 95 58 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_58_1 : PLift (rest 95 58 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_58 : Rows 95 58 59 := single (bind c_95_58_0.down c_95_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_26_0 : PLift (cut 96 26 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_26_1 : PLift (rest 96 26 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_26 : Rows 96 26 27 := single (bind c_96_26_0.down c_96_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_17_0 : PLift (cut 97 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_17_1 : PLift (rest 97 17 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_17 : Rows 97 17 18 := single (bind c_97_17_0.down c_97_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_22_0 : PLift (cut 97 22 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_22_1 : PLift (rest 97 22 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_22 : Rows 97 22 23 := single (bind c_97_22_0.down c_97_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_51 : PLift (many 97 51 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_51 : Rows 97 51 53 := block c_97_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_4_0 : PLift (cut 98 4 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_4_1 : PLift (rest 98 4 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_4 : Rows 98 4 5 := single (bind c_98_4_0.down c_98_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_5_0 : PLift (cut 98 5 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_5_1 : PLift (cut 98 5 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_5_2 : PLift (rest 98 5 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_5 : Rows 98 5 6 := single (bind c_98_5_0.down (bind c_98_5_1.down c_98_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_7_0 : PLift (cut 98 7 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_7_1 : PLift (cut 98 7 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_7_2 : PLift (rest 98 7 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_7 : Rows 98 7 8 := single (bind c_98_7_0.down (bind c_98_7_1.down c_98_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_12_0 : PLift (cut 98 12 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_12_1 : PLift (cut 98 12 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_12_2 : PLift (cut 98 12 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_12_3 : PLift (cut 98 12 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_12_4 : PLift (rest 98 12 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_12 : Rows 98 12 13 := single (bind c_98_12_0.down (bind c_98_12_1.down (bind c_98_12_2.down (bind c_98_12_3.down c_98_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_25_0 : PLift (cut 98 25 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_25_1 : PLift (cut 98 25 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_25_2 : PLift (rest 98 25 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_25 : Rows 98 25 26 := single (bind c_98_25_0.down (bind c_98_25_1.down c_98_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_35 : PLift (many 98 35 65 = true) := ⟨batched (by decide +kernel)⟩
theorem r_98_35 : Rows 98 35 100 := block c_98_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_1_0 : PLift (cut 99 1 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_1_1 : PLift (cut 99 1 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_1_2 : PLift (cut 99 1 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_1_3 : PLift (rest 99 1 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_1 : Rows 99 1 2 := single (bind c_99_1_0.down (bind c_99_1_1.down (bind c_99_1_2.down c_99_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_10_0 : PLift (cut 99 10 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_10_1 : PLift (cut 99 10 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_10_2 : PLift (rest 99 10 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_10 : Rows 99 10 11 := single (bind c_99_10_0.down (bind c_99_10_1.down c_99_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_11_0 : PLift (cut 99 11 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_11_1 : PLift (cut 99 11 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_11_2 : PLift (cut 99 11 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_11_3 : PLift (rest 99 11 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_11 : Rows 99 11 12 := single (bind c_99_11_0.down (bind c_99_11_1.down (bind c_99_11_2.down c_99_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_13_0 : PLift (cut 99 13 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_13_1 : PLift (rest 99 13 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_13 : Rows 99 13 14 := single (bind c_99_13_0.down c_99_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_18_0 : PLift (cut 99 18 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_18_1 : PLift (cut 99 18 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_18_2 : PLift (cut 99 18 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_18_3 : PLift (rest 99 18 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_18 : Rows 99 18 19 := single (bind c_99_18_0.down (bind c_99_18_1.down (bind c_99_18_2.down c_99_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_24_0 : PLift (cut 99 24 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_24_1 : PLift (cut 99 24 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_24_2 : PLift (rest 99 24 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_24 : Rows 99 24 25 := single (bind c_99_24_0.down (bind c_99_24_1.down c_99_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_29_0 : PLift (cut 99 29 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_29_1 : PLift (cut 99 29 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_29_2 : PLift (cut 99 29 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_29_3 : PLift (rest 99 29 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_29 : Rows 99 29 30 := single (bind c_99_29_0.down (bind c_99_29_1.down (bind c_99_29_2.down c_99_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_41 : PLift (many 99 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_41 : Rows 99 41 42 := block c_99_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_42 : PLift (many 99 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_42 : Rows 99 42 43 := block c_99_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_49 : PLift (many 99 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_49 : Rows 99 49 50 := block c_99_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_66 : PLift (many 99 66 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_66 : Rows 99 66 101 := block c_99_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_16_0 : PLift (cut 100 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_16_1 : PLift (cut 100 16 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_16_2 : PLift (rest 100 16 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_16 : Rows 100 16 17 := single (bind c_100_16_0.down (bind c_100_16_1.down c_100_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_21_0 : PLift (cut 100 21 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_21_1 : PLift (cut 100 21 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_21_2 : PLift (cut 100 21 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_21_3 : PLift (rest 100 21 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_21 : Rows 100 21 22 := single (bind c_100_21_0.down (bind c_100_21_1.down (bind c_100_21_2.down c_100_21_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_60_0 : PLift (cut 100 60 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_60_1 : PLift (cut 100 60 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_60_2 : PLift (rest 100 60 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_60 : Rows 100 60 61 := single (bind c_100_60_0.down (bind c_100_60_1.down c_100_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_69 : PLift (many 100 69 32 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_69 : Rows 100 69 101 := block c_100_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_1_0 : PLift (cut 101 1 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_1_1 : PLift (rest 101 1 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_1 : Rows 101 1 2 := single (bind c_101_1_0.down c_101_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_31_0 : PLift (cut 101 31 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_31_1 : PLift (cut 101 31 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_31_2 : PLift (cut 101 31 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_31_3 : PLift (cut 101 31 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_31_4 : PLift (cut 101 31 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_31_5 : PLift (rest 101 31 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_31 : Rows 101 31 32 := single (bind c_101_31_0.down (bind c_101_31_1.down (bind c_101_31_2.down (bind c_101_31_3.down (bind c_101_31_4.down c_101_31_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_1 : PLift (many 102 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_102_1 : Rows 102 1 2 := block c_102_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_27_0 : PLift (cut 102 27 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_27_1 : PLift (cut 102 27 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_27_2 : PLift (cut 102 27 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_27_3 : PLift (cut 102 27 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_27_4 : PLift (cut 102 27 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_27_5 : PLift (rest 102 27 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_27 : Rows 102 27 28 := single (bind c_102_27_0.down (bind c_102_27_1.down (bind c_102_27_2.down (bind c_102_27_3.down (bind c_102_27_4.down c_102_27_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_35 : PLift (many 102 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_102_35 : Rows 102 35 36 := block c_102_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_54 : PLift (many 102 54 33 = true) := ⟨batched (by decide +kernel)⟩
theorem r_102_54 : Rows 102 54 87 := block c_102_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_12 : PLift (many 103 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_12 : Rows 103 12 13 := block c_103_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_17_0 : PLift (cut 103 17 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_17_1 : PLift (cut 103 17 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_17_2 : PLift (cut 103 17 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_17_3 : PLift (cut 103 17 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_17_4 : PLift (cut 103 17 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_17_5 : PLift (cut 103 17 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_17_6 : PLift (rest 103 17 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_17 : Rows 103 17 18 := single (bind c_103_17_0.down (bind c_103_17_1.down (bind c_103_17_2.down (bind c_103_17_3.down (bind c_103_17_4.down (bind c_103_17_5.down c_103_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_29_0 : PLift (cut 103 29 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_29_1 : PLift (rest 103 29 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_29 : Rows 103 29 30 := single (bind c_103_29_0.down c_103_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_40_0 : PLift (cut 103 40 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_40_1 : PLift (rest 103 40 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_40 : Rows 103 40 41 := single (bind c_103_40_0.down c_103_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_44 : PLift (many 103 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_44 : Rows 103 44 45 := block c_103_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_52_0 : PLift (cut 103 52 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_52_1 : PLift (rest 103 52 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_52 : Rows 103 52 53 := single (bind c_103_52_0.down c_103_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_58 : PLift (many 103 58 26 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_58 : Rows 103 58 84 := block c_103_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_28_0 : PLift (cut 104 28 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_28_1 : PLift (cut 104 28 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_28_2 : PLift (cut 104 28 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_28_3 : PLift (cut 104 28 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_28_4 : PLift (rest 104 28 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_28 : Rows 104 28 29 := single (bind c_104_28_0.down (bind c_104_28_1.down (bind c_104_28_2.down (bind c_104_28_3.down c_104_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_43 : PLift (many 104 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_43 : Rows 104 43 44 := block c_104_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_48 : PLift (many 104 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_48 : Rows 104 48 49 := block c_104_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_50_0 : PLift (cut 104 50 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_50_1 : PLift (rest 104 50 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_50 : Rows 104 50 51 := single (bind c_104_50_0.down c_104_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_51 : PLift (many 104 51 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_51 : Rows 104 51 53 := block c_104_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_54_0 : PLift (cut 104 54 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_54_1 : PLift (rest 104 54 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_54 : Rows 104 54 55 := single (bind c_104_54_0.down c_104_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_58 : PLift (many 104 58 28 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_58 : Rows 104 58 86 := block c_104_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_3_0 : PLift (cut 105 3 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_3_1 : PLift (cut 105 3 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_3_2 : PLift (cut 105 3 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_3_3 : PLift (rest 105 3 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_3 : Rows 105 3 4 := single (bind c_105_3_0.down (bind c_105_3_1.down (bind c_105_3_2.down c_105_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_14_0 : PLift (cut 105 14 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_14_1 : PLift (cut 105 14 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_14_2 : PLift (cut 105 14 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_14_3 : PLift (cut 105 14 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_14_4 : PLift (rest 105 14 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_14 : Rows 105 14 15 := single (bind c_105_14_0.down (bind c_105_14_1.down (bind c_105_14_2.down (bind c_105_14_3.down c_105_14_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_30 : PLift (many 105 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_105_30 : Rows 105 30 31 := block c_105_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_39_0 : PLift (cut 105 39 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_39_1 : PLift (rest 105 39 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_39 : Rows 105 39 40 := single (bind c_105_39_0.down c_105_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_41_0 : PLift (cut 105 41 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_41_1 : PLift (rest 105 41 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_41 : Rows 105 41 42 := single (bind c_105_41_0.down c_105_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_47_0 : PLift (cut 105 47 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_47_1 : PLift (cut 105 47 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_47_2 : PLift (cut 105 47 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_47_3 : PLift (cut 105 47 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_47_4 : PLift (rest 105 47 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_47 : Rows 105 47 48 := single (bind c_105_47_0.down (bind c_105_47_1.down (bind c_105_47_2.down (bind c_105_47_3.down c_105_47_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_48 : PLift (many 105 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_105_48 : Rows 105 48 49 := block c_105_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_50_0 : PLift (cut 105 50 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_50_1 : PLift (cut 105 50 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_50_2 : PLift (cut 105 50 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_50_3 : PLift (rest 105 50 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_50 : Rows 105 50 51 := single (bind c_105_50_0.down (bind c_105_50_1.down (bind c_105_50_2.down c_105_50_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_12_0 : PLift (cut 106 12 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_12_1 : PLift (cut 106 12 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_12_2 : PLift (cut 106 12 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_12_3 : PLift (cut 106 12 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_12_4 : PLift (rest 106 12 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_12 : Rows 106 12 13 := single (bind c_106_12_0.down (bind c_106_12_1.down (bind c_106_12_2.down (bind c_106_12_3.down c_106_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_13_0 : PLift (cut 106 13 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_13_1 : PLift (cut 106 13 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_13_2 : PLift (rest 106 13 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_13 : Rows 106 13 14 := single (bind c_106_13_0.down (bind c_106_13_1.down c_106_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_23_0 : PLift (cut 106 23 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_23_1 : PLift (cut 106 23 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_23_2 : PLift (cut 106 23 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_23_3 : PLift (rest 106 23 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_23 : Rows 106 23 24 := single (bind c_106_23_0.down (bind c_106_23_1.down (bind c_106_23_2.down c_106_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_18_0 : PLift (cut 107 18 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_18_1 : PLift (cut 107 18 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_18_2 : PLift (rest 107 18 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_18 : Rows 107 18 19 := single (bind c_107_18_0.down (bind c_107_18_1.down c_107_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_40 : PLift (many 107 40 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_107_40 : Rows 107 40 43 := block c_107_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_55 : PLift (many 107 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_107_55 : Rows 107 55 56 := block c_107_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_11 : PLift (many 108 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_11 : Rows 108 11 12 := block c_108_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_36 : PLift (many 108 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_36 : Rows 108 36 37 := block c_108_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_37 : PLift (many 108 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_37 : Rows 108 37 38 := block c_108_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_0_0 : PLift (cut 109 0 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_0_1 : PLift (rest 109 0 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_0 : Rows 109 0 1 := single (bind c_109_0_0.down c_109_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_15_0 : PLift (cut 109 15 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_15_1 : PLift (cut 109 15 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_15_2 : PLift (rest 109 15 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_15 : Rows 109 15 16 := single (bind c_109_15_0.down (bind c_109_15_1.down c_109_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_0 : PLift (cut 109 25 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_1 : PLift (cut 109 25 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_2 : PLift (cut 109 25 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_3 : PLift (cut 109 25 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_4 : PLift (cut 109 25 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_5 : PLift (cut 109 25 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_6 : PLift (cut 109 25 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_25_7 : PLift (rest 109 25 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_25 : Rows 109 25 26 := single (bind c_109_25_0.down (bind c_109_25_1.down (bind c_109_25_2.down (bind c_109_25_3.down (bind c_109_25_4.down (bind c_109_25_5.down (bind c_109_25_6.down c_109_25_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_36 : PLift (many 109 36 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_36 : Rows 109 36 39 := block c_109_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_57_0 : PLift (cut 109 57 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_57_1 : PLift (rest 109 57 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_57 : Rows 109 57 58 := single (bind c_109_57_0.down c_109_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_10_0 : PLift (cut 110 10 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_10_1 : PLift (rest 110 10 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_10 : Rows 110 10 11 := single (bind c_110_10_0.down c_110_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_22_0 : PLift (cut 110 22 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_22_1 : PLift (cut 110 22 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_22_2 : PLift (cut 110 22 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_22_3 : PLift (cut 110 22 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_22_4 : PLift (cut 110 22 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_22_5 : PLift (rest 110 22 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_22 : Rows 110 22 23 := single (bind c_110_22_0.down (bind c_110_22_1.down (bind c_110_22_2.down (bind c_110_22_3.down (bind c_110_22_4.down c_110_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_23_0 : PLift (cut 110 23 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_23_1 : PLift (rest 110 23 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_23 : Rows 110 23 24 := single (bind c_110_23_0.down c_110_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_31_0 : PLift (cut 110 31 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_31_1 : PLift (rest 110 31 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_31 : Rows 110 31 32 := single (bind c_110_31_0.down c_110_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_44_0 : PLift (cut 110 44 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_44_1 : PLift (rest 110 44 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_44 : Rows 110 44 45 := single (bind c_110_44_0.down c_110_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_4_0 : PLift (cut 111 4 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_4_1 : PLift (cut 111 4 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_4_2 : PLift (rest 111 4 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_4 : Rows 111 4 5 := single (bind c_111_4_0.down (bind c_111_4_1.down c_111_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_8_0 : PLift (cut 111 8 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_8_1 : PLift (rest 111 8 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_8 : Rows 111 8 9 := single (bind c_111_8_0.down c_111_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_15_0 : PLift (cut 111 15 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_15_1 : PLift (cut 111 15 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_15_2 : PLift (cut 111 15 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_15_3 : PLift (cut 111 15 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_15_4 : PLift (rest 111 15 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_15 : Rows 111 15 16 := single (bind c_111_15_0.down (bind c_111_15_1.down (bind c_111_15_2.down (bind c_111_15_3.down c_111_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_31 : PLift (many 111 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_31 : Rows 111 31 32 := block c_111_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_46 : PLift (many 111 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_46 : Rows 111 46 47 := block c_111_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_47_0 : PLift (cut 111 47 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_47_1 : PLift (cut 111 47 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_47_2 : PLift (rest 111 47 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_47 : Rows 111 47 48 := single (bind c_111_47_0.down (bind c_111_47_1.down c_111_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_52_0 : PLift (cut 111 52 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_52_1 : PLift (rest 111 52 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_52 : Rows 111 52 53 := single (bind c_111_52_0.down c_111_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_4 : PLift (many 112 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_112_4 : Rows 112 4 5 := block c_112_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_6 : PLift (many 112 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_112_6 : Rows 112 6 7 := block c_112_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_21_0 : PLift (cut 113 21 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_21_1 : PLift (cut 113 21 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_21_2 : PLift (rest 113 21 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_21 : Rows 113 21 22 := single (bind c_113_21_0.down (bind c_113_21_1.down c_113_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_25_0 : PLift (cut 113 25 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_25_1 : PLift (cut 113 25 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_25_2 : PLift (cut 113 25 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_25_3 : PLift (rest 113 25 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_25 : Rows 113 25 26 := single (bind c_113_25_0.down (bind c_113_25_1.down (bind c_113_25_2.down c_113_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_27_0 : PLift (cut 113 27 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_27_1 : PLift (cut 113 27 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_27_2 : PLift (cut 113 27 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_27_3 : PLift (cut 113 27 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_27_4 : PLift (cut 113 27 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_27_5 : PLift (rest 113 27 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_27 : Rows 113 27 28 := single (bind c_113_27_0.down (bind c_113_27_1.down (bind c_113_27_2.down (bind c_113_27_3.down (bind c_113_27_4.down c_113_27_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_35 : PLift (many 113 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_113_35 : Rows 113 35 36 := block c_113_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_4_0 : PLift (cut 114 4 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_4_1 : PLift (cut 114 4 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_4_2 : PLift (rest 114 4 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_4 : Rows 114 4 5 := single (bind c_114_4_0.down (bind c_114_4_1.down c_114_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_14_0 : PLift (cut 114 14 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_14_1 : PLift (cut 114 14 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_14_2 : PLift (cut 114 14 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_14_3 : PLift (rest 114 14 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_14 : Rows 114 14 15 := single (bind c_114_14_0.down (bind c_114_14_1.down (bind c_114_14_2.down c_114_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_16_0 : PLift (cut 114 16 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_16_1 : PLift (cut 114 16 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_16_2 : PLift (rest 114 16 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_16 : Rows 114 16 17 := single (bind c_114_16_0.down (bind c_114_16_1.down c_114_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_25_0 : PLift (cut 114 25 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_25_1 : PLift (cut 114 25 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_25_2 : PLift (cut 114 25 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_25_3 : PLift (cut 114 25 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_25_4 : PLift (cut 114 25 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_25_5 : PLift (cut 114 25 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_25_6 : PLift (rest 114 25 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_25 : Rows 114 25 26 := single (bind c_114_25_0.down (bind c_114_25_1.down (bind c_114_25_2.down (bind c_114_25_3.down (bind c_114_25_4.down (bind c_114_25_5.down c_114_25_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_38 : PLift (many 114 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_38 : Rows 114 38 39 := block c_114_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_0_0 : PLift (cut 115 0 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_0_1 : PLift (cut 115 0 5 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_0_2 : PLift (rest 115 0 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_0 : Rows 115 0 1 := single (bind c_115_0_0.down (bind c_115_0_1.down c_115_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_15_0 : PLift (cut 115 15 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_15_1 : PLift (cut 115 15 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_15_2 : PLift (rest 115 15 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_15 : Rows 115 15 16 := single (bind c_115_15_0.down (bind c_115_15_1.down c_115_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_30 : PLift (many 115 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_115_30 : Rows 115 30 31 := block c_115_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_32 : PLift (many 115 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_115_32 : Rows 115 32 33 := block c_115_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_39_0 : PLift (cut 115 39 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_39_1 : PLift (rest 115 39 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_39 : Rows 115 39 40 := single (bind c_115_39_0.down c_115_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_46_0 : PLift (cut 115 46 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_46_1 : PLift (rest 115 46 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_46 : Rows 115 46 47 := single (bind c_115_46_0.down c_115_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_2_0 : PLift (cut 117 2 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_2_1 : PLift (cut 117 2 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_2_2 : PLift (cut 117 2 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_2_3 : PLift (rest 117 2 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_2 : Rows 117 2 3 := single (bind c_117_2_0.down (bind c_117_2_1.down (bind c_117_2_2.down c_117_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_0 : PLift (cut 117 15 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_1 : PLift (cut 117 15 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_2 : PLift (cut 117 15 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_3 : PLift (cut 117 15 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_4 : PLift (cut 117 15 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_5 : PLift (cut 117 15 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_6 : PLift (cut 117 15 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_7 : PLift (cut 117 15 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_15_8 : PLift (rest 117 15 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_15 : Rows 117 15 16 := single (bind c_117_15_0.down (bind c_117_15_1.down (bind c_117_15_2.down (bind c_117_15_3.down (bind c_117_15_4.down (bind c_117_15_5.down (bind c_117_15_6.down (bind c_117_15_7.down c_117_15_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_70 : PLift (many 117 70 37 = true) := ⟨batched (by decide +kernel)⟩
theorem r_117_70 : Rows 117 70 107 := block c_117_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_8_0 : PLift (cut 118 8 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_8_1 : PLift (rest 118 8 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_8 : Rows 118 8 9 := single (bind c_118_8_0.down c_118_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_24_0 : PLift (cut 118 24 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_24_1 : PLift (rest 118 24 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_24 : Rows 118 24 25 := single (bind c_118_24_0.down c_118_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_27_0 : PLift (cut 118 27 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_27_1 : PLift (cut 118 27 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_27_2 : PLift (cut 118 27 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_27_3 : PLift (cut 118 27 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_27_4 : PLift (rest 118 27 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_27 : Rows 118 27 28 := single (bind c_118_27_0.down (bind c_118_27_1.down (bind c_118_27_2.down (bind c_118_27_3.down c_118_27_4.down))))

end KThree.SupportBatch3
