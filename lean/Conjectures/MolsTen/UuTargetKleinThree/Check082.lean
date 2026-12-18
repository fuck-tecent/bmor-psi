import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_2_0 : PLift (cut 94 2 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_2_1 : PLift (cut 94 2 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_2_2 : PLift (rest 94 2 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_2 : Rows 94 2 3 := single (bind c_94_2_0.down (bind c_94_2_1.down c_94_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_9_0 : PLift (cut 94 9 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_9_1 : PLift (cut 94 9 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_9_2 : PLift (rest 94 9 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_9 : Rows 94 9 10 := single (bind c_94_9_0.down (bind c_94_9_1.down c_94_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_31_0 : PLift (cut 94 31 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_31_1 : PLift (cut 94 31 1 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_31_2 : PLift (cut 94 31 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_31_3 : PLift (cut 94 31 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_31_4 : PLift (rest 94 31 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_31 : Rows 94 31 32 := single (bind c_94_31_0.down (bind c_94_31_1.down (bind c_94_31_2.down (bind c_94_31_3.down c_94_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_39 : PLift (many 94 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_39 : Rows 94 39 40 := block c_94_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_40_0 : PLift (cut 94 40 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_40_1 : PLift (rest 94 40 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_40 : Rows 94 40 41 := single (bind c_94_40_0.down c_94_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_34 : PLift (many 95 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_95_34 : Rows 95 34 35 := block c_95_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_5 : PLift (many 96 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_5 : Rows 96 5 6 := block c_96_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_13_0 : PLift (cut 96 13 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_13_1 : PLift (rest 96 13 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_13 : Rows 96 13 14 := single (bind c_96_13_0.down c_96_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_14 : PLift (many 96 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_14 : Rows 96 14 15 := block c_96_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_17_0 : PLift (cut 96 17 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_17_1 : PLift (rest 96 17 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_17 : Rows 96 17 18 := single (bind c_96_17_0.down c_96_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_23_0 : PLift (cut 96 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_23_1 : PLift (cut 96 23 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_23_2 : PLift (cut 96 23 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_23_3 : PLift (rest 96 23 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_23 : Rows 96 23 24 := single (bind c_96_23_0.down (bind c_96_23_1.down (bind c_96_23_2.down c_96_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_45 : PLift (many 96 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_45 : Rows 96 45 46 := block c_96_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_50 : PLift (many 96 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_50 : Rows 96 50 51 := block c_96_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_2 : PLift (many 97 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_2 : Rows 97 2 3 := block c_97_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_7_0 : PLift (cut 97 7 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_7_1 : PLift (rest 97 7 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_7 : Rows 97 7 8 := single (bind c_97_7_0.down c_97_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_24_0 : PLift (cut 97 24 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_24_1 : PLift (cut 97 24 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_24_2 : PLift (rest 97 24 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_24 : Rows 97 24 25 := single (bind c_97_24_0.down (bind c_97_24_1.down c_97_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_40_0 : PLift (cut 97 40 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_40_1 : PLift (cut 97 40 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_40_2 : PLift (rest 97 40 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_40 : Rows 97 40 41 := single (bind c_97_40_0.down (bind c_97_40_1.down c_97_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_45_0 : PLift (cut 97 45 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_45_1 : PLift (rest 97 45 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_45 : Rows 97 45 46 := single (bind c_97_45_0.down c_97_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_47 : PLift (many 97 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_47 : Rows 97 47 48 := block c_97_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_3_0 : PLift (cut 98 3 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_3_1 : PLift (cut 98 3 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_3_2 : PLift (cut 98 3 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_3_3 : PLift (rest 98 3 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_3 : Rows 98 3 4 := single (bind c_98_3_0.down (bind c_98_3_1.down (bind c_98_3_2.down c_98_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_21_0 : PLift (cut 98 21 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_21_1 : PLift (cut 98 21 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_21_2 : PLift (cut 98 21 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_21_3 : PLift (rest 98 21 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_21 : Rows 98 21 22 := single (bind c_98_21_0.down (bind c_98_21_1.down (bind c_98_21_2.down c_98_21_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_34_0 : PLift (cut 98 34 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_34_1 : PLift (cut 98 34 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_34_2 : PLift (rest 98 34 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_34 : Rows 98 34 35 := single (bind c_98_34_0.down (bind c_98_34_1.down c_98_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_6_0 : PLift (cut 99 6 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_6_1 : PLift (cut 99 6 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_6_2 : PLift (rest 99 6 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_6 : Rows 99 6 7 := single (bind c_99_6_0.down (bind c_99_6_1.down c_99_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_36 : PLift (many 99 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_36 : Rows 99 36 37 := block c_99_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_44_0 : PLift (cut 99 44 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_44_1 : PLift (cut 99 44 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_44_2 : PLift (rest 99 44 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_44 : Rows 99 44 45 := single (bind c_99_44_0.down (bind c_99_44_1.down c_99_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_33_0 : PLift (cut 100 33 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_33_1 : PLift (cut 100 33 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_33_2 : PLift (rest 100 33 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_33 : Rows 100 33 34 := single (bind c_100_33_0.down (bind c_100_33_1.down c_100_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_40 : PLift (many 100 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_40 : Rows 100 40 41 := block c_100_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_49 : PLift (many 100 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_49 : Rows 100 49 50 := block c_100_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_64_0 : PLift (cut 100 64 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_64_1 : PLift (cut 100 64 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_64_2 : PLift (cut 100 64 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_64_3 : PLift (rest 100 64 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_64 : Rows 100 64 65 := single (bind c_100_64_0.down (bind c_100_64_1.down (bind c_100_64_2.down c_100_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_14_0 : PLift (cut 101 14 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_14_1 : PLift (rest 101 14 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_14 : Rows 101 14 15 := single (bind c_101_14_0.down c_101_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_26_0 : PLift (cut 101 26 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_26_1 : PLift (cut 101 26 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_26_2 : PLift (cut 101 26 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_26_3 : PLift (rest 101 26 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_26 : Rows 101 26 27 := single (bind c_101_26_0.down (bind c_101_26_1.down (bind c_101_26_2.down c_101_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_30_0 : PLift (cut 101 30 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_30_1 : PLift (rest 101 30 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_30 : Rows 101 30 31 := single (bind c_101_30_0.down c_101_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_33 : PLift (many 101 33 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_101_33 : Rows 101 33 35 := block c_101_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_20_0 : PLift (cut 102 20 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_20_1 : PLift (rest 102 20 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_20 : Rows 102 20 21 := single (bind c_102_20_0.down c_102_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_32_0 : PLift (cut 102 32 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_32_1 : PLift (rest 102 32 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_32 : Rows 102 32 33 := single (bind c_102_32_0.down c_102_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_37_0 : PLift (cut 102 37 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_37_1 : PLift (cut 102 37 3 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_37_2 : PLift (rest 102 37 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_37 : Rows 102 37 38 := single (bind c_102_37_0.down (bind c_102_37_1.down c_102_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_6 : PLift (many 103 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_6 : Rows 103 6 7 := block c_103_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_11_0 : PLift (cut 103 11 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_11_1 : PLift (cut 103 11 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_11_2 : PLift (rest 103 11 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_11 : Rows 103 11 12 := single (bind c_103_11_0.down (bind c_103_11_1.down c_103_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_22_0 : PLift (cut 103 22 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_22_1 : PLift (cut 103 22 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_22_2 : PLift (cut 103 22 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_22_3 : PLift (cut 103 22 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_22_4 : PLift (rest 103 22 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_22 : Rows 103 22 23 := single (bind c_103_22_0.down (bind c_103_22_1.down (bind c_103_22_2.down (bind c_103_22_3.down c_103_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_53_0 : PLift (cut 103 53 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_53_1 : PLift (cut 103 53 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_53_2 : PLift (rest 103 53 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_53 : Rows 103 53 54 := single (bind c_103_53_0.down (bind c_103_53_1.down c_103_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_13_0 : PLift (cut 104 13 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_13_1 : PLift (rest 104 13 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_13 : Rows 104 13 14 := single (bind c_104_13_0.down c_104_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_30 : PLift (many 104 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_30 : Rows 104 30 31 := block c_104_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_31 : PLift (many 104 31 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_31 : Rows 104 31 33 := block c_104_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_36 : PLift (many 104 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_36 : Rows 104 36 37 := block c_104_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_45_0 : PLift (cut 104 45 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_45_1 : PLift (rest 104 45 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_45 : Rows 104 45 46 := single (bind c_104_45_0.down c_104_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_6 : PLift (many 105 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_105_6 : Rows 105 6 7 := block c_105_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_7_0 : PLift (cut 105 7 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_7_1 : PLift (cut 105 7 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_7_2 : PLift (cut 105 7 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_7_3 : PLift (rest 105 7 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_7 : Rows 105 7 8 := single (bind c_105_7_0.down (bind c_105_7_1.down (bind c_105_7_2.down c_105_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_8_0 : PLift (cut 105 8 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_8_1 : PLift (cut 105 8 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_8_2 : PLift (cut 105 8 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_8_3 : PLift (rest 105 8 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_8 : Rows 105 8 9 := single (bind c_105_8_0.down (bind c_105_8_1.down (bind c_105_8_2.down c_105_8_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_12_0 : PLift (cut 105 12 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_12_1 : PLift (cut 105 12 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_12_2 : PLift (cut 105 12 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_12_3 : PLift (cut 105 12 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_12_4 : PLift (cut 105 12 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_12_5 : PLift (rest 105 12 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_12 : Rows 105 12 13 := single (bind c_105_12_0.down (bind c_105_12_1.down (bind c_105_12_2.down (bind c_105_12_3.down (bind c_105_12_4.down c_105_12_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_20_0 : PLift (cut 105 20 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_20_1 : PLift (cut 105 20 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_20_2 : PLift (cut 105 20 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_20_3 : PLift (cut 105 20 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_20_4 : PLift (rest 105 20 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_20 : Rows 105 20 21 := single (bind c_105_20_0.down (bind c_105_20_1.down (bind c_105_20_2.down (bind c_105_20_3.down c_105_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_45_0 : PLift (cut 105 45 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_45_1 : PLift (rest 105 45 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_45 : Rows 105 45 46 := single (bind c_105_45_0.down c_105_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_0_0 : PLift (cut 106 0 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_0_1 : PLift (cut 106 0 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_0_2 : PLift (rest 106 0 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_0 : Rows 106 0 1 := single (bind c_106_0_0.down (bind c_106_0_1.down c_106_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_7_0 : PLift (cut 106 7 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_7_1 : PLift (cut 106 7 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_7_2 : PLift (cut 106 7 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_7_3 : PLift (cut 106 7 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_7_4 : PLift (cut 106 7 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_7_5 : PLift (rest 106 7 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_7 : Rows 106 7 8 := single (bind c_106_7_0.down (bind c_106_7_1.down (bind c_106_7_2.down (bind c_106_7_3.down (bind c_106_7_4.down c_106_7_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_31_0 : PLift (cut 106 31 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_31_1 : PLift (rest 106 31 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_31 : Rows 106 31 32 := single (bind c_106_31_0.down c_106_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_34 : PLift (many 106 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_106_34 : Rows 106 34 35 := block c_106_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_14_0 : PLift (cut 107 14 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_14_1 : PLift (rest 107 14 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_14 : Rows 107 14 15 := single (bind c_107_14_0.down c_107_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_23_0 : PLift (cut 107 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_23_1 : PLift (rest 107 23 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_23 : Rows 107 23 24 := single (bind c_107_23_0.down c_107_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_31_0 : PLift (cut 107 31 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_31_1 : PLift (cut 107 31 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_31_2 : PLift (rest 107 31 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_31 : Rows 107 31 32 := single (bind c_107_31_0.down (bind c_107_31_1.down c_107_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_33 : PLift (many 107 33 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_107_33 : Rows 107 33 36 := block c_107_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_37 : PLift (many 107 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_107_37 : Rows 107 37 38 := block c_107_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_6_0 : PLift (cut 108 6 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_6_1 : PLift (cut 108 6 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_6_2 : PLift (cut 108 6 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_6_3 : PLift (rest 108 6 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_6 : Rows 108 6 7 := single (bind c_108_6_0.down (bind c_108_6_1.down (bind c_108_6_2.down c_108_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_13_0 : PLift (cut 108 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_13_1 : PLift (rest 108 13 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_13 : Rows 108 13 14 := single (bind c_108_13_0.down c_108_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_15_0 : PLift (cut 108 15 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_15_1 : PLift (cut 108 15 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_15_2 : PLift (cut 108 15 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_15_3 : PLift (rest 108 15 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_15 : Rows 108 15 16 := single (bind c_108_15_0.down (bind c_108_15_1.down (bind c_108_15_2.down c_108_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_23_0 : PLift (cut 108 23 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_23_1 : PLift (cut 108 23 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_23_2 : PLift (cut 108 23 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_23_3 : PLift (cut 108 23 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_23_4 : PLift (cut 108 23 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_23_5 : PLift (rest 108 23 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_23 : Rows 108 23 24 := single (bind c_108_23_0.down (bind c_108_23_1.down (bind c_108_23_2.down (bind c_108_23_3.down (bind c_108_23_4.down c_108_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_29_0 : PLift (cut 108 29 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_29_1 : PLift (cut 108 29 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_29_2 : PLift (rest 108 29 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_29 : Rows 108 29 30 := single (bind c_108_29_0.down (bind c_108_29_1.down c_108_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_30_0 : PLift (cut 108 30 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_30_1 : PLift (rest 108 30 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_30 : Rows 108 30 31 := single (bind c_108_30_0.down c_108_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_34_0 : PLift (cut 108 34 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_34_1 : PLift (rest 108 34 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_34 : Rows 108 34 35 := single (bind c_108_34_0.down c_108_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_48 : PLift (many 108 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_48 : Rows 108 48 49 := block c_108_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_3 : PLift (many 109 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_3 : Rows 109 3 4 := block c_109_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_40_0 : PLift (cut 109 40 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_40_1 : PLift (cut 109 40 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_40_2 : PLift (cut 109 40 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_40_3 : PLift (rest 109 40 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_40 : Rows 109 40 41 := single (bind c_109_40_0.down (bind c_109_40_1.down (bind c_109_40_2.down c_109_40_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_7 : PLift (many 110 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_7 : Rows 110 7 8 := block c_110_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_0 : PLift (cut 111 14 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_1 : PLift (cut 111 14 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_2 : PLift (cut 111 14 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_3 : PLift (cut 111 14 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_4 : PLift (cut 111 14 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_5 : PLift (cut 111 14 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_6 : PLift (cut 111 14 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_14_7 : PLift (rest 111 14 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_14 : Rows 111 14 15 := single (bind c_111_14_0.down (bind c_111_14_1.down (bind c_111_14_2.down (bind c_111_14_3.down (bind c_111_14_4.down (bind c_111_14_5.down (bind c_111_14_6.down c_111_14_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_2_0 : PLift (cut 112 2 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_2_1 : PLift (rest 112 2 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_2 : Rows 112 2 3 := single (bind c_112_2_0.down c_112_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_11_0 : PLift (cut 112 11 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_11_1 : PLift (cut 112 11 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_11_2 : PLift (rest 112 11 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_11 : Rows 112 11 12 := single (bind c_112_11_0.down (bind c_112_11_1.down c_112_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_34_0 : PLift (cut 112 34 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_34_1 : PLift (rest 112 34 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_34 : Rows 112 34 35 := single (bind c_112_34_0.down c_112_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_49_0 : PLift (cut 112 49 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_49_1 : PLift (rest 112 49 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_49 : Rows 112 49 50 := single (bind c_112_49_0.down c_112_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_55_0 : PLift (cut 112 55 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_55_1 : PLift (cut 112 55 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_55_2 : PLift (rest 112 55 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_55 : Rows 112 55 56 := single (bind c_112_55_0.down (bind c_112_55_1.down c_112_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_0 : PLift (cut 113 6 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_1 : PLift (cut 113 6 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_2 : PLift (cut 113 6 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_3 : PLift (cut 113 6 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_4 : PLift (cut 113 6 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_5 : PLift (cut 113 6 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_6 : PLift (cut 113 6 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_7 : PLift (cut 113 6 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_6_8 : PLift (rest 113 6 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_6 : Rows 113 6 7 := single (bind c_113_6_0.down (bind c_113_6_1.down (bind c_113_6_2.down (bind c_113_6_3.down (bind c_113_6_4.down (bind c_113_6_5.down (bind c_113_6_6.down (bind c_113_6_7.down c_113_6_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_0 : PLift (cut 113 11 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_1 : PLift (cut 113 11 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_2 : PLift (cut 113 11 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_3 : PLift (cut 113 11 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_4 : PLift (cut 113 11 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_5 : PLift (cut 113 11 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_6 : PLift (cut 113 11 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_11_7 : PLift (rest 113 11 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_11 : Rows 113 11 12 := single (bind c_113_11_0.down (bind c_113_11_1.down (bind c_113_11_2.down (bind c_113_11_3.down (bind c_113_11_4.down (bind c_113_11_5.down (bind c_113_11_6.down c_113_11_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_15_0 : PLift (cut 113 15 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_15_1 : PLift (rest 113 15 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_15 : Rows 113 15 16 := single (bind c_113_15_0.down c_113_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_24_0 : PLift (cut 113 24 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_24_1 : PLift (cut 113 24 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_24_2 : PLift (rest 113 24 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_24 : Rows 113 24 25 := single (bind c_113_24_0.down (bind c_113_24_1.down c_113_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_39 : PLift (many 113 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_113_39 : Rows 113 39 40 := block c_113_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_48 : PLift (many 113 48 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_113_48 : Rows 113 48 50 := block c_113_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_1_0 : PLift (cut 114 1 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_1_1 : PLift (cut 114 1 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_1_2 : PLift (rest 114 1 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_1 : Rows 114 1 2 := single (bind c_114_1_0.down (bind c_114_1_1.down c_114_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_35 : PLift (many 114 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_35 : Rows 114 35 36 := block c_114_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_18_0 : PLift (cut 115 18 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_18_1 : PLift (cut 115 18 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_18_2 : PLift (cut 115 18 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_18_3 : PLift (cut 115 18 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_18_4 : PLift (cut 115 18 14 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_18_5 : PLift (rest 115 18 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_18 : Rows 115 18 19 := single (bind c_115_18_0.down (bind c_115_18_1.down (bind c_115_18_2.down (bind c_115_18_3.down (bind c_115_18_4.down c_115_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_28 : PLift (many 115 28 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_115_28 : Rows 115 28 30 := block c_115_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_36 : PLift (many 115 36 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_115_36 : Rows 115 36 38 := block c_115_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_44_0 : PLift (cut 115 44 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_44_1 : PLift (rest 115 44 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_44 : Rows 115 44 45 := single (bind c_115_44_0.down c_115_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_48_0 : PLift (cut 115 48 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_48_1 : PLift (rest 115 48 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_48 : Rows 115 48 49 := single (bind c_115_48_0.down c_115_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_1_0 : PLift (cut 116 1 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_1_1 : PLift (cut 116 1 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_1_2 : PLift (cut 116 1 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_1_3 : PLift (rest 116 1 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_1 : Rows 116 1 2 := single (bind c_116_1_0.down (bind c_116_1_1.down (bind c_116_1_2.down c_116_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_28 : PLift (many 116 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_28 : Rows 116 28 29 := block c_116_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_33_0 : PLift (cut 116 33 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_33_1 : PLift (rest 116 33 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_33 : Rows 116 33 34 := single (bind c_116_33_0.down c_116_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_49_0 : PLift (cut 116 49 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_49_1 : PLift (cut 116 49 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_49_2 : PLift (rest 116 49 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_49 : Rows 116 49 50 := single (bind c_116_49_0.down (bind c_116_49_1.down c_116_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_10_0 : PLift (cut 117 10 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_10_1 : PLift (cut 117 10 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_10_2 : PLift (cut 117 10 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_10_3 : PLift (cut 117 10 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_10_4 : PLift (cut 117 10 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_10_5 : PLift (rest 117 10 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_10 : Rows 117 10 11 := single (bind c_117_10_0.down (bind c_117_10_1.down (bind c_117_10_2.down (bind c_117_10_3.down (bind c_117_10_4.down c_117_10_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_21_0 : PLift (cut 117 21 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_21_1 : PLift (cut 117 21 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_21_2 : PLift (cut 117 21 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_21_3 : PLift (cut 117 21 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_21_4 : PLift (cut 117 21 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_21_5 : PLift (rest 117 21 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_21 : Rows 117 21 22 := single (bind c_117_21_0.down (bind c_117_21_1.down (bind c_117_21_2.down (bind c_117_21_3.down (bind c_117_21_4.down c_117_21_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_42 : PLift (many 117 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_117_42 : Rows 117 42 43 := block c_117_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_60_0 : PLift (cut 117 60 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_60_1 : PLift (cut 117 60 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_60_2 : PLift (cut 117 60 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_60_3 : PLift (rest 117 60 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_60 : Rows 117 60 61 := single (bind c_117_60_0.down (bind c_117_60_1.down (bind c_117_60_2.down c_117_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_4_0 : PLift (cut 118 4 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_4_1 : PLift (rest 118 4 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_4 : Rows 118 4 5 := single (bind c_118_4_0.down c_118_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_5_0 : PLift (cut 118 5 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_5_1 : PLift (cut 118 5 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_5_2 : PLift (cut 118 5 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_5_3 : PLift (rest 118 5 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_5 : Rows 118 5 6 := single (bind c_118_5_0.down (bind c_118_5_1.down (bind c_118_5_2.down c_118_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_11_0 : PLift (cut 118 11 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_11_1 : PLift (cut 118 11 1 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_11_2 : PLift (cut 118 11 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_11_3 : PLift (cut 118 11 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_11_4 : PLift (cut 118 11 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_11_5 : PLift (rest 118 11 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_11 : Rows 118 11 12 := single (bind c_118_11_0.down (bind c_118_11_1.down (bind c_118_11_2.down (bind c_118_11_3.down (bind c_118_11_4.down c_118_11_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_19_0 : PLift (cut 118 19 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_19_1 : PLift (cut 118 19 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_19_2 : PLift (cut 118 19 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_19_3 : PLift (cut 118 19 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_19_4 : PLift (rest 118 19 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_19 : Rows 118 19 20 := single (bind c_118_19_0.down (bind c_118_19_1.down (bind c_118_19_2.down (bind c_118_19_3.down c_118_19_4.down))))

end KThree.SupportBatch3
