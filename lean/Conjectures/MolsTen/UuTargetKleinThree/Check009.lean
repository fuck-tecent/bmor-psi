import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_2_0 : PLift (cut 0 2 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_2_1 : PLift (cut 0 2 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_2_2 : PLift (rest 0 2 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_2 : Rows 0 2 3 := single (bind c_0_2_0.down (bind c_0_2_1.down c_0_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_11_0 : PLift (cut 0 11 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_11_1 : PLift (rest 0 11 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_11 : Rows 0 11 12 := single (bind c_0_11_0.down c_0_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_13_0 : PLift (cut 0 13 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_13_1 : PLift (cut 0 13 19 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_13_2 : PLift (rest 0 13 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_13 : Rows 0 13 14 := single (bind c_0_13_0.down (bind c_0_13_1.down c_0_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_34 : PLift (many 0 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_34 : Rows 0 34 35 := block c_0_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_38_0 : PLift (cut 0 38 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_38_1 : PLift (rest 0 38 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_38 : Rows 0 38 39 := single (bind c_0_38_0.down c_0_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_49_0 : PLift (cut 0 49 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_49_1 : PLift (rest 0 49 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_49 : Rows 0 49 50 := single (bind c_0_49_0.down c_0_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_0 : PLift (many 1 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_0 : Rows 1 0 1 := block c_1_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_12_0 : PLift (cut 1 12 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_12_1 : PLift (rest 1 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_12 : Rows 1 12 13 := single (bind c_1_12_0.down c_1_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_15_0 : PLift (cut 1 15 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_15_1 : PLift (cut 1 15 20 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_15_2 : PLift (rest 1 15 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_15 : Rows 1 15 16 := single (bind c_1_15_0.down (bind c_1_15_1.down c_1_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_17_0 : PLift (cut 1 17 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_17_1 : PLift (cut 1 17 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_17_2 : PLift (rest 1 17 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_17 : Rows 1 17 18 := single (bind c_1_17_0.down (bind c_1_17_1.down c_1_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_23 : PLift (many 1 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_23 : Rows 1 23 24 := block c_1_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_24_0 : PLift (cut 1 24 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_24_1 : PLift (rest 1 24 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_24 : Rows 1 24 25 := single (bind c_1_24_0.down c_1_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_44 : PLift (many 1 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_44 : Rows 1 44 45 := block c_1_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_45_0 : PLift (cut 1 45 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_45_1 : PLift (rest 1 45 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_45 : Rows 1 45 46 := single (bind c_1_45_0.down c_1_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_55 : PLift (many 1 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_55 : Rows 1 55 56 := block c_1_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_74 : PLift (many 1 74 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_74 : Rows 1 74 76 := block c_1_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_77 : PLift (many 1 77 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_77 : Rows 1 77 80 := block c_1_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_80 : PLift (many 1 80 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_80 : Rows 1 80 81 := block c_1_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_87 : PLift (many 1 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_87 : Rows 1 87 89 := block c_1_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_93 : PLift (many 1 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_93 : Rows 1 93 94 := block c_1_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_0 : PLift (many 2 0 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_0 : Rows 2 0 2 := block c_2_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_11 : PLift (many 2 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_11 : Rows 2 11 12 := block c_2_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_16 : PLift (many 2 16 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_16 : Rows 2 16 17 := block c_2_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_28_0 : PLift (cut 2 28 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_28_1 : PLift (rest 2 28 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_28 : Rows 2 28 29 := single (bind c_2_28_0.down c_2_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_34 : PLift (many 2 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_34 : Rows 2 34 35 := block c_2_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_37 : PLift (many 2 37 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_37 : Rows 2 37 39 := block c_2_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_56_0 : PLift (cut 2 56 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_56_1 : PLift (rest 2 56 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_56 : Rows 2 56 57 := single (bind c_2_56_0.down c_2_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_57_0 : PLift (cut 2 57 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_57_1 : PLift (rest 2 57 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_57 : Rows 2 57 58 := single (bind c_2_57_0.down c_2_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_32_0 : PLift (cut 3 32 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_32_1 : PLift (rest 3 32 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_32 : Rows 3 32 33 := single (bind c_3_32_0.down c_3_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_37_0 : PLift (cut 3 37 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_37_1 : PLift (cut 3 37 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_37_2 : PLift (rest 3 37 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_37 : Rows 3 37 38 := single (bind c_3_37_0.down (bind c_3_37_1.down c_3_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_92 : PLift (many 3 92 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_92 : Rows 3 92 95 := block c_3_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_100 : PLift (many 3 100 32 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_100 : Rows 3 100 132 := block c_3_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_0 : PLift (many 4 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_0 : Rows 4 0 1 := block c_4_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_30_0 : PLift (cut 4 30 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_30_1 : PLift (rest 4 30 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_30 : Rows 4 30 31 := single (bind c_4_30_0.down c_4_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_43_0 : PLift (cut 4 43 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_43_1 : PLift (rest 4 43 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_43 : Rows 4 43 44 := single (bind c_4_43_0.down c_4_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_61 : PLift (many 4 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_61 : Rows 4 61 62 := block c_4_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_63_0 : PLift (cut 4 63 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_63_1 : PLift (rest 4 63 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_63 : Rows 4 63 64 := single (bind c_4_63_0.down c_4_63_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_74 : PLift (many 4 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_74 : Rows 4 74 75 := block c_4_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_13 : PLift (many 5 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_13 : Rows 5 13 14 := block c_5_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_22 : PLift (many 5 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_22 : Rows 5 22 23 := block c_5_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_0 : PLift (cut 5 60 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_1 : PLift (cut 5 60 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_2 : PLift (cut 5 60 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_3 : PLift (cut 5 60 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_4 : PLift (cut 5 60 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_5 : PLift (cut 5 60 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_6 : PLift (cut 5 60 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_7 : PLift (cut 5 60 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_60_8 : PLift (rest 5 60 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_60 : Rows 5 60 61 := single (bind c_5_60_0.down (bind c_5_60_1.down (bind c_5_60_2.down (bind c_5_60_3.down (bind c_5_60_4.down (bind c_5_60_5.down (bind c_5_60_6.down (bind c_5_60_7.down c_5_60_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_64_0 : PLift (cut 5 64 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_64_1 : PLift (rest 5 64 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_64 : Rows 5 64 65 := single (bind c_5_64_0.down c_5_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_65_0 : PLift (cut 5 65 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_65_1 : PLift (cut 5 65 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_65_2 : PLift (rest 5 65 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_65 : Rows 5 65 66 := single (bind c_5_65_0.down (bind c_5_65_1.down c_5_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_84_0 : PLift (cut 5 84 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_84_1 : PLift (rest 5 84 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_84 : Rows 5 84 85 := single (bind c_5_84_0.down c_5_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_101 : PLift (many 5 101 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_101 : Rows 5 101 140 := block c_5_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_5_0 : PLift (cut 6 5 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_5_1 : PLift (cut 6 5 26 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_5_2 : PLift (rest 6 5 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_5 : Rows 6 5 6 := single (bind c_6_5_0.down (bind c_6_5_1.down c_6_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_7_0 : PLift (cut 6 7 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_7_1 : PLift (rest 6 7 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_7 : Rows 6 7 8 := single (bind c_6_7_0.down c_6_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_29_0 : PLift (cut 6 29 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_29_1 : PLift (cut 6 29 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_29_2 : PLift (rest 6 29 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_29 : Rows 6 29 30 := single (bind c_6_29_0.down (bind c_6_29_1.down c_6_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_69 : PLift (many 6 69 20 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_69 : Rows 6 69 89 := block c_6_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_4 : PLift (many 7 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_4 : Rows 7 4 5 := block c_7_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_0 : PLift (cut 7 18 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_1 : PLift (cut 7 18 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_2 : PLift (cut 7 18 2 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_3 : PLift (cut 7 18 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_4 : PLift (cut 7 18 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_5 : PLift (cut 7 18 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_6 : PLift (cut 7 18 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_7 : PLift (cut 7 18 30 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_8 : PLift (cut 7 18 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_9 : PLift (cut 7 18 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_18_10 : PLift (rest 7 18 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_18 : Rows 7 18 19 := single (bind c_7_18_0.down (bind c_7_18_1.down (bind c_7_18_2.down (bind c_7_18_3.down (bind c_7_18_4.down (bind c_7_18_5.down (bind c_7_18_6.down (bind c_7_18_7.down (bind c_7_18_8.down (bind c_7_18_9.down c_7_18_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_20_0 : PLift (cut 7 20 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_20_1 : PLift (rest 7 20 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_20 : Rows 7 20 21 := single (bind c_7_20_0.down c_7_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_26_0 : PLift (cut 7 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_26_1 : PLift (cut 7 26 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_26_2 : PLift (cut 7 26 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_26_3 : PLift (cut 7 26 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_26_4 : PLift (cut 7 26 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_26_5 : PLift (cut 7 26 34 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_26_6 : PLift (rest 7 26 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_26 : Rows 7 26 27 := single (bind c_7_26_0.down (bind c_7_26_1.down (bind c_7_26_2.down (bind c_7_26_3.down (bind c_7_26_4.down (bind c_7_26_5.down c_7_26_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_32_0 : PLift (cut 7 32 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_32_1 : PLift (rest 7 32 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_32 : Rows 7 32 33 := single (bind c_7_32_0.down c_7_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_49_0 : PLift (cut 7 49 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_49_1 : PLift (cut 7 49 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_49_2 : PLift (cut 7 49 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_49_3 : PLift (cut 7 49 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_49_4 : PLift (cut 7 49 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_49_5 : PLift (rest 7 49 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_49 : Rows 7 49 50 := single (bind c_7_49_0.down (bind c_7_49_1.down (bind c_7_49_2.down (bind c_7_49_3.down (bind c_7_49_4.down c_7_49_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_0 : PLift (cut 7 56 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_1 : PLift (cut 7 56 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_2 : PLift (cut 7 56 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_3 : PLift (cut 7 56 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_4 : PLift (cut 7 56 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_5 : PLift (cut 7 56 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_6 : PLift (cut 7 56 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_56_7 : PLift (rest 7 56 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_56 : Rows 7 56 57 := single (bind c_7_56_0.down (bind c_7_56_1.down (bind c_7_56_2.down (bind c_7_56_3.down (bind c_7_56_4.down (bind c_7_56_5.down (bind c_7_56_6.down c_7_56_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_57_0 : PLift (cut 7 57 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_57_1 : PLift (cut 7 57 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_57_2 : PLift (cut 7 57 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_57_3 : PLift (cut 7 57 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_57_4 : PLift (rest 7 57 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_57 : Rows 7 57 58 := single (bind c_7_57_0.down (bind c_7_57_1.down (bind c_7_57_2.down (bind c_7_57_3.down c_7_57_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_64_0 : PLift (cut 7 64 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_64_1 : PLift (cut 7 64 1 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_64_2 : PLift (cut 7 64 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_64_3 : PLift (rest 7 64 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_64 : Rows 7 64 65 := single (bind c_7_64_0.down (bind c_7_64_1.down (bind c_7_64_2.down c_7_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_5_0 : PLift (cut 8 5 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_5_1 : PLift (cut 8 5 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_5_2 : PLift (cut 8 5 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_5_3 : PLift (cut 8 5 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_5_4 : PLift (cut 8 5 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_5_5 : PLift (rest 8 5 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_5 : Rows 8 5 6 := single (bind c_8_5_0.down (bind c_8_5_1.down (bind c_8_5_2.down (bind c_8_5_3.down (bind c_8_5_4.down c_8_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_29_0 : PLift (cut 8 29 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_29_1 : PLift (cut 8 29 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_29_2 : PLift (cut 8 29 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_29_3 : PLift (cut 8 29 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_29_4 : PLift (rest 8 29 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_29 : Rows 8 29 30 := single (bind c_8_29_0.down (bind c_8_29_1.down (bind c_8_29_2.down (bind c_8_29_3.down c_8_29_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_65 : PLift (many 8 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_65 : Rows 8 65 66 := block c_8_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_74 : PLift (many 8 74 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_74 : Rows 8 74 78 := block c_8_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_65 : PLift (many 9 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_65 : Rows 9 65 66 := block c_9_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_88 : PLift (many 9 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_88 : Rows 9 88 89 := block c_9_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_19_0 : PLift (cut 10 19 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_19_1 : PLift (rest 10 19 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_19 : Rows 10 19 20 := single (bind c_10_19_0.down c_10_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_24 : PLift (many 10 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_24 : Rows 10 24 25 := block c_10_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_33 : PLift (many 10 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_33 : Rows 10 33 34 := block c_10_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_89_0 : PLift (cut 10 89 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_89_1 : PLift (rest 10 89 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_89 : Rows 10 89 90 := single (bind c_10_89_0.down c_10_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_11_0 : PLift (cut 11 11 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_11_1 : PLift (rest 11 11 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_11 : Rows 11 11 12 := single (bind c_11_11_0.down c_11_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_4 : PLift (many 12 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_4 : Rows 12 4 5 := block c_12_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_37_0 : PLift (cut 12 37 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_37_1 : PLift (cut 12 37 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_37_2 : PLift (cut 12 37 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_37_3 : PLift (cut 12 37 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_37_4 : PLift (cut 12 37 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_37_5 : PLift (rest 12 37 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_37 : Rows 12 37 38 := single (bind c_12_37_0.down (bind c_12_37_1.down (bind c_12_37_2.down (bind c_12_37_3.down (bind c_12_37_4.down c_12_37_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_48_0 : PLift (cut 12 48 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_48_1 : PLift (cut 12 48 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_48_2 : PLift (rest 12 48 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_48 : Rows 12 48 49 := single (bind c_12_48_0.down (bind c_12_48_1.down c_12_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_55_0 : PLift (cut 12 55 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_55_1 : PLift (cut 12 55 5 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_55_2 : PLift (rest 12 55 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_55 : Rows 12 55 56 := single (bind c_12_55_0.down (bind c_12_55_1.down c_12_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_70 : PLift (many 12 70 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_70 : Rows 12 70 71 := block c_12_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_73 : PLift (many 12 73 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_73 : Rows 12 73 76 := block c_12_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_99 : PLift (many 12 99 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_99 : Rows 12 99 103 := block c_12_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_6_0 : PLift (cut 13 6 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_6_1 : PLift (cut 13 6 13 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_6_2 : PLift (rest 13 6 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_6 : Rows 13 6 7 := single (bind c_13_6_0.down (bind c_13_6_1.down c_13_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_16_0 : PLift (cut 13 16 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_16_1 : PLift (cut 13 16 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_16_2 : PLift (cut 13 16 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_16_3 : PLift (cut 13 16 19 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_16_4 : PLift (cut 13 16 29 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_16_5 : PLift (rest 13 16 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_16 : Rows 13 16 17 := single (bind c_13_16_0.down (bind c_13_16_1.down (bind c_13_16_2.down (bind c_13_16_3.down (bind c_13_16_4.down c_13_16_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_3_0 : PLift (cut 14 3 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_3_1 : PLift (cut 14 3 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_3_2 : PLift (cut 14 3 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_3_3 : PLift (rest 14 3 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_3 : Rows 14 3 4 := single (bind c_14_3_0.down (bind c_14_3_1.down (bind c_14_3_2.down c_14_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_13_0 : PLift (cut 14 13 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_13_1 : PLift (rest 14 13 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_13 : Rows 14 13 14 := single (bind c_14_13_0.down c_14_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_14 : PLift (many 14 14 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_14 : Rows 14 14 16 := block c_14_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_23 : PLift (many 14 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_23 : Rows 14 23 24 := block c_14_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_63_0 : PLift (cut 14 63 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_63_1 : PLift (cut 14 63 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_63_2 : PLift (rest 14 63 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_63 : Rows 14 63 64 := single (bind c_14_63_0.down (bind c_14_63_1.down c_14_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_6_0 : PLift (cut 15 6 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_6_1 : PLift (rest 15 6 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_6 : Rows 15 6 7 := single (bind c_15_6_0.down c_15_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_17_0 : PLift (cut 15 17 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_17_1 : PLift (cut 15 17 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_17_2 : PLift (cut 15 17 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_17_3 : PLift (cut 15 17 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_17_4 : PLift (cut 15 17 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_17_5 : PLift (cut 15 17 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_17_6 : PLift (rest 15 17 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_17 : Rows 15 17 18 := single (bind c_15_17_0.down (bind c_15_17_1.down (bind c_15_17_2.down (bind c_15_17_3.down (bind c_15_17_4.down (bind c_15_17_5.down c_15_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_80 : PLift (many 15 80 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_80 : Rows 15 80 85 := block c_15_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_0_0 : PLift (cut 16 0 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_0_1 : PLift (cut 16 0 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_0_2 : PLift (cut 16 0 22 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_0_3 : PLift (cut 16 0 39 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_0_4 : PLift (cut 16 0 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_0_5 : PLift (rest 16 0 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_0 : Rows 16 0 1 := single (bind c_16_0_0.down (bind c_16_0_1.down (bind c_16_0_2.down (bind c_16_0_3.down (bind c_16_0_4.down c_16_0_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_15_0 : PLift (cut 16 15 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_15_1 : PLift (cut 16 15 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_15_2 : PLift (cut 16 15 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_15_3 : PLift (rest 16 15 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_15 : Rows 16 15 16 := single (bind c_16_15_0.down (bind c_16_15_1.down (bind c_16_15_2.down c_16_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_24_0 : PLift (cut 16 24 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_24_1 : PLift (rest 16 24 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_24 : Rows 16 24 25 := single (bind c_16_24_0.down c_16_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_28 : PLift (many 16 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_28 : Rows 16 28 29 := block c_16_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_36_0 : PLift (cut 16 36 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_36_1 : PLift (cut 16 36 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_36_2 : PLift (rest 16 36 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_36 : Rows 16 36 37 := single (bind c_16_36_0.down (bind c_16_36_1.down c_16_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_38_0 : PLift (cut 16 38 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_38_1 : PLift (rest 16 38 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_38 : Rows 16 38 39 := single (bind c_16_38_0.down c_16_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_52_0 : PLift (cut 16 52 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_52_1 : PLift (rest 16 52 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_52 : Rows 16 52 53 := single (bind c_16_52_0.down c_16_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_81 : PLift (many 16 81 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_81 : Rows 16 81 83 := block c_16_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_95_0 : PLift (cut 16 95 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_95_1 : PLift (cut 16 95 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_95_2 : PLift (rest 16 95 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_95 : Rows 16 95 96 := single (bind c_16_95_0.down (bind c_16_95_1.down c_16_95_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_16_0 : PLift (cut 17 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_16_1 : PLift (cut 17 16 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_16_2 : PLift (cut 17 16 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_16_3 : PLift (cut 17 16 25 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_16_4 : PLift (rest 17 16 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_16 : Rows 17 16 17 := single (bind c_17_16_0.down (bind c_17_16_1.down (bind c_17_16_2.down (bind c_17_16_3.down c_17_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_41_0 : PLift (cut 17 41 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_41_1 : PLift (rest 17 41 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_41 : Rows 17 41 42 := single (bind c_17_41_0.down c_17_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_56_0 : PLift (cut 17 56 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_56_1 : PLift (cut 17 56 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_56_2 : PLift (cut 17 56 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_56_3 : PLift (cut 17 56 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_56_4 : PLift (cut 17 56 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_56_5 : PLift (rest 17 56 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_56 : Rows 17 56 57 := single (bind c_17_56_0.down (bind c_17_56_1.down (bind c_17_56_2.down (bind c_17_56_3.down (bind c_17_56_4.down c_17_56_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_106_0 : PLift (cut 17 106 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_106_1 : PLift (rest 17 106 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_106 : Rows 17 106 107 := single (bind c_17_106_0.down c_17_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_4_0 : PLift (cut 18 4 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_4_1 : PLift (cut 18 4 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_4_2 : PLift (cut 18 4 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_4_3 : PLift (cut 18 4 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_4_4 : PLift (rest 18 4 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_4 : Rows 18 4 5 := single (bind c_18_4_0.down (bind c_18_4_1.down (bind c_18_4_2.down (bind c_18_4_3.down c_18_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_5_0 : PLift (cut 18 5 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_5_1 : PLift (rest 18 5 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_5 : Rows 18 5 6 := single (bind c_18_5_0.down c_18_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_13_0 : PLift (cut 18 13 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_13_1 : PLift (cut 18 13 5 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_13_2 : PLift (cut 18 13 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_13_3 : PLift (rest 18 13 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_13 : Rows 18 13 14 := single (bind c_18_13_0.down (bind c_18_13_1.down (bind c_18_13_2.down c_18_13_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_22_0 : PLift (cut 18 22 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_22_1 : PLift (cut 18 22 15 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_22_2 : PLift (rest 18 22 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_22 : Rows 18 22 23 := single (bind c_18_22_0.down (bind c_18_22_1.down c_18_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_28_0 : PLift (cut 18 28 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_28_1 : PLift (cut 18 28 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_28_2 : PLift (rest 18 28 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_28 : Rows 18 28 29 := single (bind c_18_28_0.down (bind c_18_28_1.down c_18_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_30_0 : PLift (cut 18 30 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_30_1 : PLift (cut 18 30 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_30_2 : PLift (rest 18 30 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_30 : Rows 18 30 31 := single (bind c_18_30_0.down (bind c_18_30_1.down c_18_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_47 : PLift (many 18 47 9 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_47 : Rows 18 47 56 := block c_18_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_57 : PLift (many 18 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_57 : Rows 18 57 58 := block c_18_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_58_0 : PLift (cut 18 58 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_58_1 : PLift (cut 18 58 4 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_58_2 : PLift (rest 18 58 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_58 : Rows 18 58 59 := single (bind c_18_58_0.down (bind c_18_58_1.down c_18_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_15_0 : PLift (cut 19 15 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_15_1 : PLift (cut 19 15 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_15_2 : PLift (cut 19 15 22 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_15_3 : PLift (cut 19 15 32 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_15_4 : PLift (cut 19 15 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_15_5 : PLift (cut 19 15 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_15_6 : PLift (rest 19 15 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_15 : Rows 19 15 16 := single (bind c_19_15_0.down (bind c_19_15_1.down (bind c_19_15_2.down (bind c_19_15_3.down (bind c_19_15_4.down (bind c_19_15_5.down c_19_15_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_0 : PLift (cut 19 31 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_1 : PLift (cut 19 31 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_2 : PLift (cut 19 31 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_3 : PLift (cut 19 31 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_4 : PLift (cut 19 31 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_5 : PLift (cut 19 31 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_6 : PLift (cut 19 31 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_7 : PLift (cut 19 31 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_8 : PLift (cut 19 31 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_9 : PLift (cut 19 31 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_31_10 : PLift (rest 19 31 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_31 : Rows 19 31 32 := single (bind c_19_31_0.down (bind c_19_31_1.down (bind c_19_31_2.down (bind c_19_31_3.down (bind c_19_31_4.down (bind c_19_31_5.down (bind c_19_31_6.down (bind c_19_31_7.down (bind c_19_31_8.down (bind c_19_31_9.down c_19_31_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_43 : PLift (many 19 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_43 : Rows 19 43 44 := block c_19_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_53_0 : PLift (cut 19 53 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_53_1 : PLift (rest 19 53 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_53 : Rows 19 53 54 := single (bind c_19_53_0.down c_19_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_56_0 : PLift (cut 19 56 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_56_1 : PLift (cut 19 56 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_56_2 : PLift (cut 19 56 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_56_3 : PLift (cut 19 56 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_56_4 : PLift (cut 19 56 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_56_5 : PLift (rest 19 56 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_56 : Rows 19 56 57 := single (bind c_19_56_0.down (bind c_19_56_1.down (bind c_19_56_2.down (bind c_19_56_3.down (bind c_19_56_4.down c_19_56_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_73_0 : PLift (cut 19 73 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_73_1 : PLift (rest 19 73 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_73 : Rows 19 73 74 := single (bind c_19_73_0.down c_19_73_1.down)

end KThree.SupportBatch3
