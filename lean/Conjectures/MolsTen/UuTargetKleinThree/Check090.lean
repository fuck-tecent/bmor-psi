import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_0_0 : PLift (cut 94 0 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_0_1 : PLift (rest 94 0 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_0 : Rows 94 0 1 := single (bind c_94_0_0.down c_94_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_1_0 : PLift (cut 94 1 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_1_1 : PLift (cut 94 1 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_1_2 : PLift (rest 94 1 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_1 : Rows 94 1 2 := single (bind c_94_1_0.down (bind c_94_1_1.down c_94_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_37 : PLift (many 94 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_37 : Rows 94 37 38 := block c_94_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_52 : PLift (many 94 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_52 : Rows 94 52 53 := block c_94_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_54 : PLift (many 94 54 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_54 : Rows 94 54 56 := block c_94_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_58_0 : PLift (cut 94 58 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_58_1 : PLift (rest 94 58 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_58 : Rows 94 58 59 := single (bind c_94_58_0.down c_94_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_1_0 : PLift (cut 95 1 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_1_1 : PLift (cut 95 1 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_1_2 : PLift (cut 95 1 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_1_3 : PLift (cut 95 1 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_1_4 : PLift (rest 95 1 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_1 : Rows 95 1 2 := single (bind c_95_1_0.down (bind c_95_1_1.down (bind c_95_1_2.down (bind c_95_1_3.down c_95_1_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_4_0 : PLift (cut 95 4 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_4_1 : PLift (rest 95 4 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_4 : Rows 95 4 5 := single (bind c_95_4_0.down c_95_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_10_0 : PLift (cut 95 10 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_10_1 : PLift (cut 95 10 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_10_2 : PLift (rest 95 10 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_10 : Rows 95 10 11 := single (bind c_95_10_0.down (bind c_95_10_1.down c_95_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_14_0 : PLift (cut 95 14 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_14_1 : PLift (cut 95 14 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_14_2 : PLift (rest 95 14 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_14 : Rows 95 14 15 := single (bind c_95_14_0.down (bind c_95_14_1.down c_95_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_30_0 : PLift (cut 95 30 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_30_1 : PLift (cut 95 30 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_30_2 : PLift (cut 95 30 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_30_3 : PLift (rest 95 30 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_30 : Rows 95 30 31 := single (bind c_95_30_0.down (bind c_95_30_1.down (bind c_95_30_2.down c_95_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_6_0 : PLift (cut 96 6 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_6_1 : PLift (cut 96 6 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_6_2 : PLift (rest 96 6 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_6 : Rows 96 6 7 := single (bind c_96_6_0.down (bind c_96_6_1.down c_96_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_10_0 : PLift (cut 96 10 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_10_1 : PLift (rest 96 10 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_10 : Rows 96 10 11 := single (bind c_96_10_0.down c_96_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_16_0 : PLift (cut 96 16 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_16_1 : PLift (cut 96 16 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_16_2 : PLift (cut 96 16 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_16_3 : PLift (rest 96 16 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_16 : Rows 96 16 17 := single (bind c_96_16_0.down (bind c_96_16_1.down (bind c_96_16_2.down c_96_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_51_0 : PLift (cut 96 51 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_51_1 : PLift (rest 96 51 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_51 : Rows 96 51 52 := single (bind c_96_51_0.down c_96_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_0 : PLift (cut 97 15 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_1 : PLift (cut 97 15 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_2 : PLift (cut 97 15 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_3 : PLift (cut 97 15 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_4 : PLift (cut 97 15 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_5 : PLift (cut 97 15 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_6 : PLift (cut 97 15 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_7 : PLift (cut 97 15 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_15_8 : PLift (rest 97 15 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_15 : Rows 97 15 16 := single (bind c_97_15_0.down (bind c_97_15_1.down (bind c_97_15_2.down (bind c_97_15_3.down (bind c_97_15_4.down (bind c_97_15_5.down (bind c_97_15_6.down (bind c_97_15_7.down c_97_15_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_23 : PLift (many 97 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_23 : Rows 97 23 24 := block c_97_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_33 : PLift (many 97 33 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_33 : Rows 97 33 36 := block c_97_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_55_0 : PLift (cut 97 55 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_55_1 : PLift (rest 97 55 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_55 : Rows 97 55 56 := single (bind c_97_55_0.down c_97_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_3 : PLift (many 99 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_3 : Rows 99 3 4 := block c_99_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_30_0 : PLift (cut 99 30 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_30_1 : PLift (cut 99 30 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_30_2 : PLift (cut 99 30 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_30_3 : PLift (rest 99 30 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_30 : Rows 99 30 31 := single (bind c_99_30_0.down (bind c_99_30_1.down (bind c_99_30_2.down c_99_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_38_0 : PLift (cut 99 38 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_38_1 : PLift (rest 99 38 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_38 : Rows 99 38 39 := single (bind c_99_38_0.down c_99_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_45_0 : PLift (cut 99 45 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_45_1 : PLift (cut 99 45 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_45_2 : PLift (cut 99 45 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_45_3 : PLift (cut 99 45 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_45_4 : PLift (rest 99 45 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_45 : Rows 99 45 46 := single (bind c_99_45_0.down (bind c_99_45_1.down (bind c_99_45_2.down (bind c_99_45_3.down c_99_45_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_57_0 : PLift (cut 99 57 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_57_1 : PLift (rest 99 57 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_57 : Rows 99 57 58 := single (bind c_99_57_0.down c_99_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_0_0 : PLift (cut 100 0 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_0_1 : PLift (cut 100 0 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_0_2 : PLift (rest 100 0 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_0 : Rows 100 0 1 := single (bind c_100_0_0.down (bind c_100_0_1.down c_100_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_2_0 : PLift (cut 100 2 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_2_1 : PLift (cut 100 2 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_2_2 : PLift (rest 100 2 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_2 : Rows 100 2 3 := single (bind c_100_2_0.down (bind c_100_2_1.down c_100_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_13_0 : PLift (cut 100 13 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_13_1 : PLift (rest 100 13 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_13 : Rows 100 13 14 := single (bind c_100_13_0.down c_100_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_55 : PLift (many 100 55 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_55 : Rows 100 55 57 := block c_100_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_61 : PLift (many 100 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_61 : Rows 100 61 62 := block c_100_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_7_0 : PLift (cut 101 7 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_7_1 : PLift (cut 101 7 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_7_2 : PLift (rest 101 7 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_7 : Rows 101 7 8 := single (bind c_101_7_0.down (bind c_101_7_1.down c_101_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_11 : PLift (many 101 11 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_101_11 : Rows 101 11 13 := block c_101_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_16_0 : PLift (cut 101 16 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_16_1 : PLift (cut 101 16 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_16_2 : PLift (cut 101 16 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_16_3 : PLift (rest 101 16 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_16 : Rows 101 16 17 := single (bind c_101_16_0.down (bind c_101_16_1.down (bind c_101_16_2.down c_101_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_42_0 : PLift (cut 101 42 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_42_1 : PLift (cut 101 42 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_42_2 : PLift (rest 101 42 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_42 : Rows 101 42 43 := single (bind c_101_42_0.down (bind c_101_42_1.down c_101_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_49 : PLift (many 101 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_101_49 : Rows 101 49 50 := block c_101_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_55_0 : PLift (cut 101 55 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_55_1 : PLift (rest 101 55 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_55 : Rows 101 55 56 := single (bind c_101_55_0.down c_101_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_14_0 : PLift (cut 102 14 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_14_1 : PLift (cut 102 14 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_14_2 : PLift (cut 102 14 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_14_3 : PLift (cut 102 14 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_14_4 : PLift (cut 102 14 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_14_5 : PLift (cut 102 14 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_14_6 : PLift (rest 102 14 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_14 : Rows 102 14 15 := single (bind c_102_14_0.down (bind c_102_14_1.down (bind c_102_14_2.down (bind c_102_14_3.down (bind c_102_14_4.down (bind c_102_14_5.down c_102_14_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_19_0 : PLift (cut 102 19 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_19_1 : PLift (cut 102 19 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_19_2 : PLift (cut 102 19 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_19_3 : PLift (cut 102 19 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_19_4 : PLift (cut 102 19 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_19_5 : PLift (cut 102 19 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_19_6 : PLift (rest 102 19 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_19 : Rows 102 19 20 := single (bind c_102_19_0.down (bind c_102_19_1.down (bind c_102_19_2.down (bind c_102_19_3.down (bind c_102_19_4.down (bind c_102_19_5.down c_102_19_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_21_0 : PLift (cut 102 21 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_21_1 : PLift (cut 102 21 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_21_2 : PLift (rest 102 21 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_21 : Rows 102 21 22 := single (bind c_102_21_0.down (bind c_102_21_1.down c_102_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_44_0 : PLift (cut 102 44 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_44_1 : PLift (rest 102 44 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_44 : Rows 102 44 45 := single (bind c_102_44_0.down c_102_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_0_0 : PLift (cut 103 0 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_0_1 : PLift (cut 103 0 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_0_2 : PLift (cut 103 0 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_0_3 : PLift (rest 103 0 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_0 : Rows 103 0 1 := single (bind c_103_0_0.down (bind c_103_0_1.down (bind c_103_0_2.down c_103_0_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_27_0 : PLift (cut 103 27 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_27_1 : PLift (cut 103 27 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_27_2 : PLift (cut 103 27 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_27_3 : PLift (cut 103 27 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_27_4 : PLift (rest 103 27 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_27 : Rows 103 27 28 := single (bind c_103_27_0.down (bind c_103_27_1.down (bind c_103_27_2.down (bind c_103_27_3.down c_103_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_32_0 : PLift (cut 103 32 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_32_1 : PLift (rest 103 32 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_32 : Rows 103 32 33 := single (bind c_103_32_0.down c_103_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_38_0 : PLift (cut 103 38 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_38_1 : PLift (rest 103 38 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_38 : Rows 103 38 39 := single (bind c_103_38_0.down c_103_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_51 : PLift (many 103 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_51 : Rows 103 51 52 := block c_103_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_54_0 : PLift (cut 103 54 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_54_1 : PLift (cut 103 54 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_54_2 : PLift (rest 103 54 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_54 : Rows 103 54 55 := single (bind c_103_54_0.down (bind c_103_54_1.down c_103_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_57_0 : PLift (cut 103 57 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_57_1 : PLift (rest 103 57 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_57 : Rows 103 57 58 := single (bind c_103_57_0.down c_103_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_17_0 : PLift (cut 104 17 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_17_1 : PLift (cut 104 17 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_17_2 : PLift (cut 104 17 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_17_3 : PLift (rest 104 17 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_17 : Rows 104 17 18 := single (bind c_104_17_0.down (bind c_104_17_1.down (bind c_104_17_2.down c_104_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_42 : PLift (many 104 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_42 : Rows 104 42 43 := block c_104_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_55 : PLift (many 104 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_55 : Rows 104 55 56 := block c_104_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_21_0 : PLift (cut 105 21 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_21_1 : PLift (cut 105 21 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_21_2 : PLift (rest 105 21 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_21 : Rows 105 21 22 := single (bind c_105_21_0.down (bind c_105_21_1.down c_105_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_35_0 : PLift (cut 105 35 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_35_1 : PLift (rest 105 35 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_35 : Rows 105 35 36 := single (bind c_105_35_0.down c_105_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_37_0 : PLift (cut 105 37 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_37_1 : PLift (rest 105 37 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_37 : Rows 105 37 38 := single (bind c_105_37_0.down c_105_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_46_0 : PLift (cut 105 46 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_46_1 : PLift (rest 105 46 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_46 : Rows 105 46 47 := single (bind c_105_46_0.down c_105_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_15_0 : PLift (cut 106 15 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_15_1 : PLift (cut 106 15 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_15_2 : PLift (cut 106 15 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_15_3 : PLift (rest 106 15 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_15 : Rows 106 15 16 := single (bind c_106_15_0.down (bind c_106_15_1.down (bind c_106_15_2.down c_106_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_18_0 : PLift (cut 106 18 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_18_1 : PLift (cut 106 18 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_18_2 : PLift (rest 106 18 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_18 : Rows 106 18 19 := single (bind c_106_18_0.down (bind c_106_18_1.down c_106_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_39_0 : PLift (cut 106 39 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_39_1 : PLift (rest 106 39 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_39 : Rows 106 39 40 := single (bind c_106_39_0.down c_106_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_2_0 : PLift (cut 107 2 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_2_1 : PLift (cut 107 2 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_2_2 : PLift (rest 107 2 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_2 : Rows 107 2 3 := single (bind c_107_2_0.down (bind c_107_2_1.down c_107_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_13_0 : PLift (cut 107 13 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_13_1 : PLift (rest 107 13 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_13 : Rows 107 13 14 := single (bind c_107_13_0.down c_107_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_9 : PLift (many 108 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_9 : Rows 108 9 10 := block c_108_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_35_0 : PLift (cut 108 35 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_35_1 : PLift (rest 108 35 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_35 : Rows 108 35 36 := single (bind c_108_35_0.down c_108_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_11 : PLift (many 109 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_11 : Rows 109 11 12 := block c_109_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_18_0 : PLift (cut 109 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_18_1 : PLift (cut 109 18 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_18_2 : PLift (rest 109 18 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_18 : Rows 109 18 19 := single (bind c_109_18_0.down (bind c_109_18_1.down c_109_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_21_0 : PLift (cut 109 21 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_21_1 : PLift (cut 109 21 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_21_2 : PLift (cut 109 21 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_21_3 : PLift (cut 109 21 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_21_4 : PLift (rest 109 21 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_21 : Rows 109 21 22 := single (bind c_109_21_0.down (bind c_109_21_1.down (bind c_109_21_2.down (bind c_109_21_3.down c_109_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_29 : PLift (many 109 29 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_29 : Rows 109 29 31 := block c_109_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_53 : PLift (many 109 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_53 : Rows 109 53 54 := block c_109_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_4_0 : PLift (cut 110 4 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_4_1 : PLift (rest 110 4 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_4 : Rows 110 4 5 := single (bind c_110_4_0.down c_110_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_5 : PLift (many 110 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_5 : Rows 110 5 6 := block c_110_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_11_0 : PLift (cut 110 11 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_11_1 : PLift (rest 110 11 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_11 : Rows 110 11 12 := single (bind c_110_11_0.down c_110_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_25_0 : PLift (cut 110 25 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_25_1 : PLift (cut 110 25 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_25_2 : PLift (cut 110 25 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_25_3 : PLift (cut 110 25 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_25_4 : PLift (cut 110 25 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_25_5 : PLift (rest 110 25 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_25 : Rows 110 25 26 := single (bind c_110_25_0.down (bind c_110_25_1.down (bind c_110_25_2.down (bind c_110_25_3.down (bind c_110_25_4.down c_110_25_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_35 : PLift (many 110 35 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_35 : Rows 110 35 37 := block c_110_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_38 : PLift (many 110 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_38 : Rows 110 38 39 := block c_110_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_40_0 : PLift (cut 110 40 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_40_1 : PLift (rest 110 40 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_40 : Rows 110 40 41 := single (bind c_110_40_0.down c_110_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_55 : PLift (many 110 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_55 : Rows 110 55 56 := block c_110_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_3 : PLift (many 111 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_3 : Rows 111 3 4 := block c_111_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_22_0 : PLift (cut 111 22 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_22_1 : PLift (cut 111 22 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_22_2 : PLift (cut 111 22 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_22_3 : PLift (rest 111 22 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_22 : Rows 111 22 23 := single (bind c_111_22_0.down (bind c_111_22_1.down (bind c_111_22_2.down c_111_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_27_0 : PLift (cut 111 27 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_27_1 : PLift (rest 111 27 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_27 : Rows 111 27 28 := single (bind c_111_27_0.down c_111_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_42 : PLift (many 111 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_42 : Rows 111 42 43 := block c_111_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_45 : PLift (many 111 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_45 : Rows 111 45 46 := block c_111_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_5_0 : PLift (cut 112 5 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_5_1 : PLift (cut 112 5 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_5_2 : PLift (cut 112 5 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_5_3 : PLift (rest 112 5 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_5 : Rows 112 5 6 := single (bind c_112_5_0.down (bind c_112_5_1.down (bind c_112_5_2.down c_112_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_15_0 : PLift (cut 112 15 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_15_1 : PLift (cut 112 15 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_15_2 : PLift (cut 112 15 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_15_3 : PLift (cut 112 15 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_15_4 : PLift (rest 112 15 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_15 : Rows 112 15 16 := single (bind c_112_15_0.down (bind c_112_15_1.down (bind c_112_15_2.down (bind c_112_15_3.down c_112_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_0 : PLift (cut 112 16 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_1 : PLift (cut 112 16 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_2 : PLift (cut 112 16 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_3 : PLift (cut 112 16 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_4 : PLift (cut 112 16 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_5 : PLift (cut 112 16 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_6 : PLift (cut 112 16 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_7 : PLift (cut 112 16 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_16_8 : PLift (rest 112 16 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_16 : Rows 112 16 17 := single (bind c_112_16_0.down (bind c_112_16_1.down (bind c_112_16_2.down (bind c_112_16_3.down (bind c_112_16_4.down (bind c_112_16_5.down (bind c_112_16_6.down (bind c_112_16_7.down c_112_16_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_27_0 : PLift (cut 112 27 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_27_1 : PLift (cut 112 27 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_27_2 : PLift (cut 112 27 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_27_3 : PLift (cut 112 27 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_27_4 : PLift (rest 112 27 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_27 : Rows 112 27 28 := single (bind c_112_27_0.down (bind c_112_27_1.down (bind c_112_27_2.down (bind c_112_27_3.down c_112_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_54 : PLift (many 112 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_112_54 : Rows 112 54 55 := block c_112_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_17_0 : PLift (cut 114 17 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_17_1 : PLift (cut 114 17 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_17_2 : PLift (cut 114 17 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_17_3 : PLift (cut 114 17 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_17_4 : PLift (rest 114 17 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_17 : Rows 114 17 18 := single (bind c_114_17_0.down (bind c_114_17_1.down (bind c_114_17_2.down (bind c_114_17_3.down c_114_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_27_0 : PLift (cut 114 27 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_27_1 : PLift (cut 114 27 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_27_2 : PLift (cut 114 27 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_27_3 : PLift (rest 114 27 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_27 : Rows 114 27 28 := single (bind c_114_27_0.down (bind c_114_27_1.down (bind c_114_27_2.down c_114_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_33_0 : PLift (cut 114 33 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_33_1 : PLift (cut 114 33 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_33_2 : PLift (cut 114 33 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_33_3 : PLift (rest 114 33 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_33 : Rows 114 33 34 := single (bind c_114_33_0.down (bind c_114_33_1.down (bind c_114_33_2.down c_114_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_31_0 : PLift (cut 115 31 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_31_1 : PLift (rest 115 31 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_31 : Rows 115 31 32 := single (bind c_115_31_0.down c_115_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_45_0 : PLift (cut 115 45 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_45_1 : PLift (rest 115 45 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_45 : Rows 115 45 46 := single (bind c_115_45_0.down c_115_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_53_0 : PLift (cut 115 53 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_53_1 : PLift (rest 115 53 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_53 : Rows 115 53 54 := single (bind c_115_53_0.down c_115_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_54_0 : PLift (cut 115 54 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_54_1 : PLift (cut 115 54 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_54_2 : PLift (rest 115 54 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_54 : Rows 115 54 55 := single (bind c_115_54_0.down (bind c_115_54_1.down c_115_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_2 : PLift (many 116 2 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_2 : Rows 116 2 4 := block c_116_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_5_0 : PLift (cut 116 5 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_5_1 : PLift (rest 116 5 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_5 : Rows 116 5 6 := single (bind c_116_5_0.down c_116_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_6 : PLift (many 116 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_6 : Rows 116 6 8 := block c_116_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_12_0 : PLift (cut 116 12 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_12_1 : PLift (cut 116 12 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_12_2 : PLift (cut 116 12 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_12_3 : PLift (cut 116 12 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_12_4 : PLift (rest 116 12 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_12 : Rows 116 12 13 := single (bind c_116_12_0.down (bind c_116_12_1.down (bind c_116_12_2.down (bind c_116_12_3.down c_116_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_23 : PLift (many 116 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_23 : Rows 116 23 24 := block c_116_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_24_0 : PLift (cut 116 24 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_24_1 : PLift (cut 116 24 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_24_2 : PLift (rest 116 24 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_24 : Rows 116 24 25 := single (bind c_116_24_0.down (bind c_116_24_1.down c_116_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_45 : PLift (many 116 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_45 : Rows 116 45 46 := block c_116_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_59_0 : PLift (cut 116 59 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_59_1 : PLift (cut 116 59 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_59_2 : PLift (rest 116 59 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_59 : Rows 116 59 60 := single (bind c_116_59_0.down (bind c_116_59_1.down c_116_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_5_0 : PLift (cut 117 5 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_5_1 : PLift (cut 117 5 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_5_2 : PLift (cut 117 5 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_5_3 : PLift (cut 117 5 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_5_4 : PLift (cut 117 5 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_5_5 : PLift (rest 117 5 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_5 : Rows 117 5 6 := single (bind c_117_5_0.down (bind c_117_5_1.down (bind c_117_5_2.down (bind c_117_5_3.down (bind c_117_5_4.down c_117_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_18_0 : PLift (cut 117 18 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_18_1 : PLift (cut 117 18 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_18_2 : PLift (cut 117 18 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_18_3 : PLift (cut 117 18 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_18_4 : PLift (cut 117 18 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_18_5 : PLift (rest 117 18 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_18 : Rows 117 18 19 := single (bind c_117_18_0.down (bind c_117_18_1.down (bind c_117_18_2.down (bind c_117_18_3.down (bind c_117_18_4.down c_117_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_43 : PLift (many 117 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_117_43 : Rows 117 43 44 := block c_117_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_10_0 : PLift (cut 118 10 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_10_1 : PLift (cut 118 10 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_10_2 : PLift (cut 118 10 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_10_3 : PLift (cut 118 10 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_10_4 : PLift (cut 118 10 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_10_5 : PLift (rest 118 10 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_10 : Rows 118 10 11 := single (bind c_118_10_0.down (bind c_118_10_1.down (bind c_118_10_2.down (bind c_118_10_3.down (bind c_118_10_4.down c_118_10_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_29_0 : PLift (cut 118 29 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_29_1 : PLift (cut 118 29 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_29_2 : PLift (cut 118 29 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_29_3 : PLift (rest 118 29 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_29 : Rows 118 29 30 := single (bind c_118_29_0.down (bind c_118_29_1.down (bind c_118_29_2.down c_118_29_3.down)))

end KThree.SupportBatch3
