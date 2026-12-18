import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_25_0 : PLift (cut 94 25 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_25_1 : PLift (cut 94 25 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_25_2 : PLift (cut 94 25 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_25_3 : PLift (cut 94 25 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_25_4 : PLift (cut 94 25 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_25_5 : PLift (rest 94 25 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_25 : Rows 94 25 26 := single (bind c_94_25_0.down (bind c_94_25_1.down (bind c_94_25_2.down (bind c_94_25_3.down (bind c_94_25_4.down c_94_25_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_32 : PLift (many 94 32 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_32 : Rows 94 32 34 := block c_94_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_34 : PLift (many 94 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_34 : Rows 94 34 35 := block c_94_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_41_0 : PLift (cut 94 41 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_41_1 : PLift (rest 94 41 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_41 : Rows 94 41 42 := single (bind c_94_41_0.down c_94_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_66_0 : PLift (cut 94 66 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_66_1 : PLift (rest 94 66 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_66 : Rows 94 66 67 := single (bind c_94_66_0.down c_94_66_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_6_0 : PLift (cut 95 6 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_6_1 : PLift (cut 95 6 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_6_2 : PLift (cut 95 6 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_6_3 : PLift (cut 95 6 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_6_4 : PLift (rest 95 6 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_6 : Rows 95 6 7 := single (bind c_95_6_0.down (bind c_95_6_1.down (bind c_95_6_2.down (bind c_95_6_3.down c_95_6_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_7_0 : PLift (cut 95 7 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_7_1 : PLift (cut 95 7 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_7_2 : PLift (rest 95 7 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_7 : Rows 95 7 8 := single (bind c_95_7_0.down (bind c_95_7_1.down c_95_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_8_0 : PLift (cut 95 8 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_8_1 : PLift (cut 95 8 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_8_2 : PLift (cut 95 8 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_8_3 : PLift (cut 95 8 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_8_4 : PLift (cut 95 8 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_8_5 : PLift (cut 95 8 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_8_6 : PLift (rest 95 8 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_8 : Rows 95 8 9 := single (bind c_95_8_0.down (bind c_95_8_1.down (bind c_95_8_2.down (bind c_95_8_3.down (bind c_95_8_4.down (bind c_95_8_5.down c_95_8_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_20_0 : PLift (cut 95 20 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_20_1 : PLift (cut 95 20 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_20_2 : PLift (rest 95 20 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_20 : Rows 95 20 21 := single (bind c_95_20_0.down (bind c_95_20_1.down c_95_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_29_0 : PLift (cut 95 29 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_29_1 : PLift (cut 95 29 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_29_2 : PLift (cut 95 29 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_29_3 : PLift (cut 95 29 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_29_4 : PLift (rest 95 29 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_29 : Rows 95 29 30 := single (bind c_95_29_0.down (bind c_95_29_1.down (bind c_95_29_2.down (bind c_95_29_3.down c_95_29_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_51 : PLift (many 95 51 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_95_51 : Rows 95 51 55 := block c_95_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_32_0 : PLift (cut 96 32 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_32_1 : PLift (rest 96 32 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_32 : Rows 96 32 33 := single (bind c_96_32_0.down c_96_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_41 : PLift (many 96 41 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_41 : Rows 96 41 43 := block c_96_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_58 : PLift (many 96 58 32 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_58 : Rows 96 58 90 := block c_96_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_4_0 : PLift (cut 97 4 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_4_1 : PLift (rest 97 4 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_4 : Rows 97 4 5 := single (bind c_97_4_0.down c_97_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_8_0 : PLift (cut 97 8 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_8_1 : PLift (rest 97 8 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_8 : Rows 97 8 9 := single (bind c_97_8_0.down c_97_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_0_0 : PLift (cut 98 0 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_0_1 : PLift (cut 98 0 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_0_2 : PLift (rest 98 0 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_0 : Rows 98 0 1 := single (bind c_98_0_0.down (bind c_98_0_1.down c_98_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_22_0 : PLift (cut 98 22 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_22_1 : PLift (rest 98 22 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_22 : Rows 98 22 23 := single (bind c_98_22_0.down c_98_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_24_0 : PLift (cut 98 24 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_24_1 : PLift (cut 98 24 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_24_2 : PLift (cut 98 24 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_24_3 : PLift (cut 98 24 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_24_4 : PLift (rest 98 24 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_24 : Rows 98 24 25 := single (bind c_98_24_0.down (bind c_98_24_1.down (bind c_98_24_2.down (bind c_98_24_3.down c_98_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_9_0 : PLift (cut 99 9 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_9_1 : PLift (cut 99 9 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_9_2 : PLift (cut 99 9 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_9_3 : PLift (rest 99 9 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_9 : Rows 99 9 10 := single (bind c_99_9_0.down (bind c_99_9_1.down (bind c_99_9_2.down c_99_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_54 : PLift (many 99 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_54 : Rows 99 54 55 := block c_99_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_62 : PLift (many 99 62 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_62 : Rows 99 62 63 := block c_99_62.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_65_0 : PLift (cut 99 65 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_65_1 : PLift (cut 99 65 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_65_2 : PLift (rest 99 65 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_65 : Rows 99 65 66 := single (bind c_99_65_0.down (bind c_99_65_1.down c_99_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_12_0 : PLift (cut 100 12 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_12_1 : PLift (cut 100 12 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_12_2 : PLift (cut 100 12 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_12_3 : PLift (rest 100 12 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_12 : Rows 100 12 13 := single (bind c_100_12_0.down (bind c_100_12_1.down (bind c_100_12_2.down c_100_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_22_0 : PLift (cut 100 22 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_22_1 : PLift (cut 100 22 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_22_2 : PLift (cut 100 22 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_22_3 : PLift (cut 100 22 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_22_4 : PLift (rest 100 22 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_22 : Rows 100 22 23 := single (bind c_100_22_0.down (bind c_100_22_1.down (bind c_100_22_2.down (bind c_100_22_3.down c_100_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_34_0 : PLift (cut 100 34 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_34_1 : PLift (rest 100 34 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_34 : Rows 100 34 35 := single (bind c_100_34_0.down c_100_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_68_0 : PLift (cut 100 68 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_68_1 : PLift (rest 100 68 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_68 : Rows 100 68 69 := single (bind c_100_68_0.down c_100_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_56 : PLift (many 101 56 31 = true) := ⟨batched (by decide +kernel)⟩
theorem r_101_56 : Rows 101 56 87 := block c_101_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_36_0 : PLift (cut 102 36 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_36_1 : PLift (cut 102 36 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_36_2 : PLift (cut 102 36 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_36_3 : PLift (rest 102 36 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_36 : Rows 102 36 37 := single (bind c_102_36_0.down (bind c_102_36_1.down (bind c_102_36_2.down c_102_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_43_0 : PLift (cut 102 43 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_43_1 : PLift (rest 102 43 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_43 : Rows 102 43 44 := single (bind c_102_43_0.down c_102_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_49_0 : PLift (cut 102 49 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_49_1 : PLift (rest 102 49 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_49 : Rows 102 49 50 := single (bind c_102_49_0.down c_102_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_26_0 : PLift (cut 103 26 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_26_1 : PLift (rest 103 26 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_26 : Rows 103 26 27 := single (bind c_103_26_0.down c_103_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_30 : PLift (many 103 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_30 : Rows 103 30 31 := block c_103_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_49 : PLift (many 103 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_49 : Rows 103 49 50 := block c_103_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_7 : PLift (many 104 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_7 : Rows 104 7 8 := block c_104_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_27_0 : PLift (cut 104 27 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_27_1 : PLift (cut 104 27 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_27_2 : PLift (rest 104 27 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_27 : Rows 104 27 28 := single (bind c_104_27_0.down (bind c_104_27_1.down c_104_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_33 : PLift (many 104 33 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_33 : Rows 104 33 35 := block c_104_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_37_0 : PLift (cut 104 37 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_37_1 : PLift (rest 104 37 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_37 : Rows 104 37 38 := single (bind c_104_37_0.down c_104_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_5_0 : PLift (cut 105 5 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_5_1 : PLift (rest 105 5 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_5 : Rows 105 5 6 := single (bind c_105_5_0.down c_105_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_9_0 : PLift (cut 105 9 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_9_1 : PLift (cut 105 9 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_9_2 : PLift (cut 105 9 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_9_3 : PLift (cut 105 9 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_9_4 : PLift (rest 105 9 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_9 : Rows 105 9 10 := single (bind c_105_9_0.down (bind c_105_9_1.down (bind c_105_9_2.down (bind c_105_9_3.down c_105_9_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_13_0 : PLift (cut 105 13 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_13_1 : PLift (rest 105 13 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_13 : Rows 105 13 14 := single (bind c_105_13_0.down c_105_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_25_0 : PLift (cut 105 25 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_25_1 : PLift (cut 105 25 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_25_2 : PLift (cut 105 25 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_25_3 : PLift (cut 105 25 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_25_4 : PLift (rest 105 25 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_25 : Rows 105 25 26 := single (bind c_105_25_0.down (bind c_105_25_1.down (bind c_105_25_2.down (bind c_105_25_3.down c_105_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_28_0 : PLift (cut 105 28 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_28_1 : PLift (cut 105 28 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_28_2 : PLift (cut 105 28 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_28_3 : PLift (rest 105 28 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_28 : Rows 105 28 29 := single (bind c_105_28_0.down (bind c_105_28_1.down (bind c_105_28_2.down c_105_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_33 : PLift (many 105 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_105_33 : Rows 105 33 34 := block c_105_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_40 : PLift (many 105 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_105_40 : Rows 105 40 41 := block c_105_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_4_0 : PLift (cut 106 4 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_4_1 : PLift (cut 106 4 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_4_2 : PLift (rest 106 4 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_4 : Rows 106 4 5 := single (bind c_106_4_0.down (bind c_106_4_1.down c_106_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_6 : PLift (many 106 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_106_6 : Rows 106 6 7 := block c_106_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_17_0 : PLift (cut 106 17 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_17_1 : PLift (cut 106 17 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_17_2 : PLift (cut 106 17 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_17_3 : PLift (rest 106 17 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_17 : Rows 106 17 18 := single (bind c_106_17_0.down (bind c_106_17_1.down (bind c_106_17_2.down c_106_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_33_0 : PLift (cut 106 33 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_33_1 : PLift (rest 106 33 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_33 : Rows 106 33 34 := single (bind c_106_33_0.down c_106_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_36 : PLift (many 106 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_106_36 : Rows 106 36 37 := block c_106_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_43_0 : PLift (cut 106 43 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_43_1 : PLift (rest 106 43 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_43 : Rows 106 43 44 := single (bind c_106_43_0.down c_106_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_50_0 : PLift (cut 106 50 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_50_1 : PLift (cut 106 50 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_50_2 : PLift (cut 106 50 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_50_3 : PLift (cut 106 50 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_50_4 : PLift (rest 106 50 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_50 : Rows 106 50 51 := single (bind c_106_50_0.down (bind c_106_50_1.down (bind c_106_50_2.down (bind c_106_50_3.down c_106_50_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_9_0 : PLift (cut 107 9 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_9_1 : PLift (cut 107 9 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_9_2 : PLift (cut 107 9 4 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_9_3 : PLift (rest 107 9 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_9 : Rows 107 9 10 := single (bind c_107_9_0.down (bind c_107_9_1.down (bind c_107_9_2.down c_107_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_25_0 : PLift (cut 107 25 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_25_1 : PLift (rest 107 25 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_25 : Rows 107 25 26 := single (bind c_107_25_0.down c_107_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_54 : PLift (many 107 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_107_54 : Rows 107 54 55 := block c_107_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_56_0 : PLift (cut 107 56 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_56_1 : PLift (cut 107 56 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_56_2 : PLift (rest 107 56 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_56 : Rows 107 56 57 := single (bind c_107_56_0.down (bind c_107_56_1.down c_107_56_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_17_0 : PLift (cut 108 17 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_17_1 : PLift (cut 108 17 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_17_2 : PLift (rest 108 17 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_17 : Rows 108 17 18 := single (bind c_108_17_0.down (bind c_108_17_1.down c_108_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_26_0 : PLift (cut 108 26 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_26_1 : PLift (cut 108 26 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_26_2 : PLift (cut 108 26 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_26_3 : PLift (cut 108 26 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_26_4 : PLift (cut 108 26 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_26_5 : PLift (cut 108 26 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_26_6 : PLift (rest 108 26 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_26 : Rows 108 26 27 := single (bind c_108_26_0.down (bind c_108_26_1.down (bind c_108_26_2.down (bind c_108_26_3.down (bind c_108_26_4.down (bind c_108_26_5.down c_108_26_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_39 : PLift (many 108 39 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_39 : Rows 108 39 41 := block c_108_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_9 : PLift (many 109 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_9 : Rows 109 9 10 := block c_109_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_24_0 : PLift (cut 109 24 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_24_1 : PLift (rest 109 24 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_24 : Rows 109 24 25 := single (bind c_109_24_0.down c_109_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_28_0 : PLift (cut 109 28 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_28_1 : PLift (cut 109 28 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_28_2 : PLift (cut 109 28 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_28_3 : PLift (cut 109 28 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_28_4 : PLift (cut 109 28 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_28_5 : PLift (rest 109 28 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_28 : Rows 109 28 29 := single (bind c_109_28_0.down (bind c_109_28_1.down (bind c_109_28_2.down (bind c_109_28_3.down (bind c_109_28_4.down c_109_28_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_34 : PLift (many 109 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_34 : Rows 109 34 35 := block c_109_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_41_0 : PLift (cut 109 41 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_41_1 : PLift (rest 109 41 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_41 : Rows 109 41 42 := single (bind c_109_41_0.down c_109_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_1_0 : PLift (cut 110 1 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_1_1 : PLift (cut 110 1 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_1_2 : PLift (rest 110 1 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_1 : Rows 110 1 2 := single (bind c_110_1_0.down (bind c_110_1_1.down c_110_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_9_0 : PLift (cut 110 9 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_9_1 : PLift (cut 110 9 4 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_9_2 : PLift (cut 110 9 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_9_3 : PLift (rest 110 9 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_9 : Rows 110 9 10 := single (bind c_110_9_0.down (bind c_110_9_1.down (bind c_110_9_2.down c_110_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_53 : PLift (many 110 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_53 : Rows 110 53 54 := block c_110_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_12_0 : PLift (cut 111 12 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_12_1 : PLift (cut 111 12 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_12_2 : PLift (cut 111 12 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_12_3 : PLift (rest 111 12 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_12 : Rows 111 12 13 := single (bind c_111_12_0.down (bind c_111_12_1.down (bind c_111_12_2.down c_111_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_16_0 : PLift (cut 111 16 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_16_1 : PLift (cut 111 16 3 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_16_2 : PLift (cut 111 16 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_16_3 : PLift (rest 111 16 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_16 : Rows 111 16 17 := single (bind c_111_16_0.down (bind c_111_16_1.down (bind c_111_16_2.down c_111_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_18_0 : PLift (cut 111 18 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_18_1 : PLift (cut 111 18 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_18_2 : PLift (cut 111 18 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_18_3 : PLift (cut 111 18 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_18_4 : PLift (cut 111 18 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_18_5 : PLift (rest 111 18 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_18 : Rows 111 18 19 := single (bind c_111_18_0.down (bind c_111_18_1.down (bind c_111_18_2.down (bind c_111_18_3.down (bind c_111_18_4.down c_111_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_25_0 : PLift (cut 111 25 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_25_1 : PLift (rest 111 25 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_25 : Rows 111 25 26 := single (bind c_111_25_0.down c_111_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_26 : PLift (many 111 26 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_26 : Rows 111 26 27 := block c_111_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_33_0 : PLift (cut 111 33 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_33_1 : PLift (cut 111 33 1 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_33_2 : PLift (rest 111 33 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_33 : Rows 111 33 34 := single (bind c_111_33_0.down (bind c_111_33_1.down c_111_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_34 : PLift (many 111 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_34 : Rows 111 34 35 := block c_111_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_48_0 : PLift (cut 111 48 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_48_1 : PLift (rest 111 48 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_48 : Rows 111 48 49 := single (bind c_111_48_0.down c_111_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_3 : PLift (many 112 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_112_3 : Rows 112 3 4 := block c_112_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_18_0 : PLift (cut 112 18 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_18_1 : PLift (cut 112 18 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_18_2 : PLift (rest 112 18 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_18 : Rows 112 18 19 := single (bind c_112_18_0.down (bind c_112_18_1.down c_112_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_28_0 : PLift (cut 112 28 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_28_1 : PLift (cut 112 28 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_28_2 : PLift (cut 112 28 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_28_3 : PLift (cut 112 28 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_28_4 : PLift (rest 112 28 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_28 : Rows 112 28 29 := single (bind c_112_28_0.down (bind c_112_28_1.down (bind c_112_28_2.down (bind c_112_28_3.down c_112_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_32 : PLift (many 112 32 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_112_32 : Rows 112 32 34 := block c_112_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_40 : PLift (many 112 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_112_40 : Rows 112 40 41 := block c_112_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_43_0 : PLift (cut 112 43 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_43_1 : PLift (rest 112 43 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_43 : Rows 112 43 44 := single (bind c_112_43_0.down c_112_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_44_0 : PLift (cut 112 44 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_44_1 : PLift (rest 112 44 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_44 : Rows 112 44 45 := single (bind c_112_44_0.down c_112_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_52_0 : PLift (cut 112 52 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_52_1 : PLift (rest 112 52 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_52 : Rows 112 52 53 := single (bind c_112_52_0.down c_112_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_56_0 : PLift (cut 112 56 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_56_1 : PLift (rest 112 56 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_56 : Rows 112 56 57 := single (bind c_112_56_0.down c_112_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_7_0 : PLift (cut 113 7 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_7_1 : PLift (rest 113 7 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_7 : Rows 113 7 8 := single (bind c_113_7_0.down c_113_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_22_0 : PLift (cut 113 22 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_22_1 : PLift (cut 113 22 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_22_2 : PLift (rest 113 22 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_22 : Rows 113 22 23 := single (bind c_113_22_0.down (bind c_113_22_1.down c_113_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_5 : PLift (many 114 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_5 : Rows 114 5 6 := block c_114_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_12_0 : PLift (cut 114 12 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_12_1 : PLift (rest 114 12 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_12 : Rows 114 12 13 := single (bind c_114_12_0.down c_114_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_22_0 : PLift (cut 114 22 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_22_1 : PLift (cut 114 22 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_22_2 : PLift (cut 114 22 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_22_3 : PLift (rest 114 22 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_22 : Rows 114 22 23 := single (bind c_114_22_0.down (bind c_114_22_1.down (bind c_114_22_2.down c_114_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_44 : PLift (many 114 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_44 : Rows 114 44 45 := block c_114_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_11_0 : PLift (cut 115 11 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_11_1 : PLift (cut 115 11 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_11_2 : PLift (cut 115 11 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_11_3 : PLift (cut 115 11 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_11_4 : PLift (cut 115 11 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_11_5 : PLift (rest 115 11 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_11 : Rows 115 11 12 := single (bind c_115_11_0.down (bind c_115_11_1.down (bind c_115_11_2.down (bind c_115_11_3.down (bind c_115_11_4.down c_115_11_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_16_0 : PLift (cut 115 16 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_16_1 : PLift (cut 115 16 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_16_2 : PLift (rest 115 16 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_16 : Rows 115 16 17 := single (bind c_115_16_0.down (bind c_115_16_1.down c_115_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_51_0 : PLift (cut 115 51 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_51_1 : PLift (rest 115 51 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_51 : Rows 115 51 52 := single (bind c_115_51_0.down c_115_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_8 : PLift (many 116 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_8 : Rows 116 8 9 := block c_116_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_19_0 : PLift (cut 116 19 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_19_1 : PLift (cut 116 19 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_19_2 : PLift (rest 116 19 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_19 : Rows 116 19 20 := single (bind c_116_19_0.down (bind c_116_19_1.down c_116_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_28_0 : PLift (cut 117 28 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_28_1 : PLift (rest 117 28 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_28 : Rows 117 28 29 := single (bind c_117_28_0.down c_117_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_34_0 : PLift (cut 117 34 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_34_1 : PLift (rest 117 34 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_34 : Rows 117 34 35 := single (bind c_117_34_0.down c_117_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_39_0 : PLift (cut 117 39 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_39_1 : PLift (cut 117 39 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_39_2 : PLift (rest 117 39 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_39 : Rows 117 39 40 := single (bind c_117_39_0.down (bind c_117_39_1.down c_117_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_46_0 : PLift (cut 117 46 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_46_1 : PLift (cut 117 46 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_46_2 : PLift (cut 117 46 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_46_3 : PLift (rest 117 46 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_46 : Rows 117 46 47 := single (bind c_117_46_0.down (bind c_117_46_1.down (bind c_117_46_2.down c_117_46_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_50_0 : PLift (cut 117 50 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_50_1 : PLift (cut 117 50 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_50_2 : PLift (cut 117 50 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_50_3 : PLift (rest 117 50 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_50 : Rows 117 50 51 := single (bind c_117_50_0.down (bind c_117_50_1.down (bind c_117_50_2.down c_117_50_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_0_0 : PLift (cut 118 0 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_0_1 : PLift (cut 118 0 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_0_2 : PLift (rest 118 0 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_0 : Rows 118 0 1 := single (bind c_118_0_0.down (bind c_118_0_1.down c_118_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_0 : PLift (cut 118 31 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_1 : PLift (cut 118 31 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_2 : PLift (cut 118 31 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_3 : PLift (cut 118 31 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_4 : PLift (cut 118 31 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_5 : PLift (cut 118 31 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_6 : PLift (cut 118 31 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_7 : PLift (cut 118 31 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_8 : PLift (cut 118 31 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_31_9 : PLift (rest 118 31 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_31 : Rows 118 31 32 := single (bind c_118_31_0.down (bind c_118_31_1.down (bind c_118_31_2.down (bind c_118_31_3.down (bind c_118_31_4.down (bind c_118_31_5.down (bind c_118_31_6.down (bind c_118_31_7.down (bind c_118_31_8.down c_118_31_9.down)))))))))

end KThree.SupportBatch3
