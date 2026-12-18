import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_31_0 : PLift (cut 0 31 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_31_1 : PLift (cut 0 31 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_31_2 : PLift (cut 0 31 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_31_3 : PLift (cut 0 31 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_31_4 : PLift (cut 0 31 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_31_5 : PLift (rest 0 31 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_31 : Rows 0 31 32 := single (bind c_0_31_0.down (bind c_0_31_1.down (bind c_0_31_2.down (bind c_0_31_3.down (bind c_0_31_4.down c_0_31_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_6_0 : PLift (cut 1 6 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_6_1 : PLift (rest 1 6 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_6 : Rows 1 6 7 := single (bind c_1_6_0.down c_1_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_22_0 : PLift (cut 1 22 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_22_1 : PLift (rest 1 22 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_22 : Rows 1 22 23 := single (bind c_1_22_0.down c_1_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_40_0 : PLift (cut 1 40 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_40_1 : PLift (rest 1 40 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_40 : Rows 1 40 41 := single (bind c_1_40_0.down c_1_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_76 : PLift (many 1 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_76 : Rows 1 76 77 := block c_1_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_3_0 : PLift (cut 2 3 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_3_1 : PLift (rest 2 3 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_3 : Rows 2 3 4 := single (bind c_2_3_0.down c_2_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_6_0 : PLift (cut 2 6 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_6_1 : PLift (rest 2 6 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_6 : Rows 2 6 7 := single (bind c_2_6_0.down c_2_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_48 : PLift (many 2 48 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_48 : Rows 2 48 50 := block c_2_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_62 : PLift (many 2 62 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_62 : Rows 2 62 64 := block c_2_62.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_67 : PLift (many 2 67 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_67 : Rows 2 67 70 := block c_2_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_79 : PLift (many 2 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_79 : Rows 2 79 81 := block c_2_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_81 : PLift (many 2 81 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_81 : Rows 2 81 84 := block c_2_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_5 : PLift (many 3 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_5 : Rows 3 5 6 := block c_3_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_11_0 : PLift (cut 3 11 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_11_1 : PLift (rest 3 11 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_11 : Rows 3 11 12 := single (bind c_3_11_0.down c_3_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_23_0 : PLift (cut 3 23 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_23_1 : PLift (rest 3 23 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_23 : Rows 3 23 24 := single (bind c_3_23_0.down c_3_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_26_0 : PLift (cut 3 26 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_26_1 : PLift (cut 3 26 21 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_26_2 : PLift (rest 3 26 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_26 : Rows 3 26 27 := single (bind c_3_26_0.down (bind c_3_26_1.down c_3_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_43_0 : PLift (cut 3 43 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_43_1 : PLift (rest 3 43 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_43 : Rows 3 43 44 := single (bind c_3_43_0.down c_3_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_59_0 : PLift (cut 3 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_59_1 : PLift (cut 3 59 4 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_59_2 : PLift (rest 3 59 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_59 : Rows 3 59 60 := single (bind c_3_59_0.down (bind c_3_59_1.down c_3_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_65_0 : PLift (cut 3 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_65_1 : PLift (rest 3 65 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_65 : Rows 3 65 66 := single (bind c_3_65_0.down c_3_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_82 : PLift (many 3 82 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_82 : Rows 3 82 87 := block c_3_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_98 : PLift (many 3 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_98 : Rows 3 98 99 := block c_3_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_58_0 : PLift (cut 4 58 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_58_1 : PLift (cut 4 58 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_58_2 : PLift (cut 4 58 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_58_3 : PLift (rest 4 58 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_58 : Rows 4 58 59 := single (bind c_4_58_0.down (bind c_4_58_1.down (bind c_4_58_2.down c_4_58_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_77 : PLift (many 4 77 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_77 : Rows 4 77 81 := block c_4_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_83 : PLift (many 4 83 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_83 : Rows 4 83 87 := block c_4_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_96 : PLift (many 4 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_96 : Rows 4 96 98 := block c_4_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_15_0 : PLift (cut 5 15 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_15_1 : PLift (cut 5 15 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_15_2 : PLift (rest 5 15 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_15 : Rows 5 15 16 := single (bind c_5_15_0.down (bind c_5_15_1.down c_5_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_59_0 : PLift (cut 5 59 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_59_1 : PLift (cut 5 59 3 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_59_2 : PLift (rest 5 59 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_59 : Rows 5 59 60 := single (bind c_5_59_0.down (bind c_5_59_1.down c_5_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_61_0 : PLift (cut 5 61 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_61_1 : PLift (cut 5 61 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_61_2 : PLift (cut 5 61 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_61_3 : PLift (rest 5 61 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_61 : Rows 5 61 62 := single (bind c_5_61_0.down (bind c_5_61_1.down (bind c_5_61_2.down c_5_61_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_88 : PLift (many 5 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_88 : Rows 5 88 90 := block c_5_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_99 : PLift (many 5 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_99 : Rows 5 99 100 := block c_5_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_28 : PLift (many 6 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_28 : Rows 6 28 29 := block c_6_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_46 : PLift (many 6 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_46 : Rows 6 46 47 := block c_6_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_10_0 : PLift (cut 7 10 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_10_1 : PLift (cut 7 10 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_10_2 : PLift (cut 7 10 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_10_3 : PLift (cut 7 10 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_10_4 : PLift (cut 7 10 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_10_5 : PLift (rest 7 10 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_10 : Rows 7 10 11 := single (bind c_7_10_0.down (bind c_7_10_1.down (bind c_7_10_2.down (bind c_7_10_3.down (bind c_7_10_4.down c_7_10_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_14_0 : PLift (cut 7 14 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_14_1 : PLift (cut 7 14 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_14_2 : PLift (cut 7 14 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_14_3 : PLift (cut 7 14 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_14_4 : PLift (rest 7 14 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_14 : Rows 7 14 15 := single (bind c_7_14_0.down (bind c_7_14_1.down (bind c_7_14_2.down (bind c_7_14_3.down c_7_14_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_51_0 : PLift (cut 7 51 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_51_1 : PLift (cut 7 51 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_51_2 : PLift (cut 7 51 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_51_3 : PLift (cut 7 51 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_51_4 : PLift (cut 7 51 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_51_5 : PLift (rest 7 51 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_51 : Rows 7 51 52 := single (bind c_7_51_0.down (bind c_7_51_1.down (bind c_7_51_2.down (bind c_7_51_3.down (bind c_7_51_4.down c_7_51_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_71_0 : PLift (cut 7 71 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_71_1 : PLift (cut 7 71 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_71_2 : PLift (cut 7 71 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_71_3 : PLift (cut 7 71 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_71_4 : PLift (rest 7 71 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_71 : Rows 7 71 72 := single (bind c_7_71_0.down (bind c_7_71_1.down (bind c_7_71_2.down (bind c_7_71_3.down c_7_71_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_78_0 : PLift (cut 7 78 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_78_1 : PLift (rest 7 78 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_78 : Rows 7 78 79 := single (bind c_7_78_0.down c_7_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_81_0 : PLift (cut 7 81 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_81_1 : PLift (cut 7 81 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_81_2 : PLift (rest 7 81 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_81 : Rows 7 81 82 := single (bind c_7_81_0.down (bind c_7_81_1.down c_7_81_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_82_0 : PLift (cut 7 82 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_82_1 : PLift (cut 7 82 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_82_2 : PLift (rest 7 82 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_82 : Rows 7 82 83 := single (bind c_7_82_0.down (bind c_7_82_1.down c_7_82_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_89_0 : PLift (cut 7 89 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_89_1 : PLift (rest 7 89 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_89 : Rows 7 89 90 := single (bind c_7_89_0.down c_7_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_93 : PLift (many 7 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_93 : Rows 7 93 94 := block c_7_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_94_0 : PLift (cut 7 94 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_94_1 : PLift (cut 7 94 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_94_2 : PLift (rest 7 94 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_94 : Rows 7 94 95 := single (bind c_7_94_0.down (bind c_7_94_1.down c_7_94_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_102 : PLift (many 7 102 34 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_102 : Rows 7 102 136 := block c_7_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_22 : PLift (many 8 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_22 : Rows 8 22 23 := block c_8_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_25 : PLift (many 8 25 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_25 : Rows 8 25 27 := block c_8_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_35 : PLift (many 8 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_35 : Rows 8 35 36 := block c_8_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_95 : PLift (many 8 95 41 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_95 : Rows 8 95 136 := block c_8_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_14 : PLift (many 9 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_14 : Rows 9 14 15 := block c_9_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_23_0 : PLift (cut 9 23 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_23_1 : PLift (rest 9 23 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_23 : Rows 9 23 24 := single (bind c_9_23_0.down c_9_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_34_0 : PLift (cut 9 34 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_34_1 : PLift (cut 9 34 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_34_2 : PLift (cut 9 34 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_34_3 : PLift (rest 9 34 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_34 : Rows 9 34 35 := single (bind c_9_34_0.down (bind c_9_34_1.down (bind c_9_34_2.down c_9_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_35_0 : PLift (cut 9 35 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_35_1 : PLift (rest 9 35 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_35 : Rows 9 35 36 := single (bind c_9_35_0.down c_9_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_55 : PLift (many 9 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_55 : Rows 9 55 56 := block c_9_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_58 : PLift (many 9 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_58 : Rows 9 58 59 := block c_9_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_66_0 : PLift (cut 9 66 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_66_1 : PLift (rest 9 66 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_66 : Rows 9 66 67 := single (bind c_9_66_0.down c_9_66_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_68_0 : PLift (cut 9 68 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_68_1 : PLift (cut 9 68 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_68_2 : PLift (cut 9 68 9 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_68_3 : PLift (rest 9 68 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_68 : Rows 9 68 69 := single (bind c_9_68_0.down (bind c_9_68_1.down (bind c_9_68_2.down c_9_68_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_96_0 : PLift (cut 9 96 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_96_1 : PLift (cut 9 96 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_96_2 : PLift (rest 9 96 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_96 : Rows 9 96 97 := single (bind c_9_96_0.down (bind c_9_96_1.down c_9_96_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_100_0 : PLift (cut 9 100 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_100_1 : PLift (rest 9 100 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_100 : Rows 9 100 101 := single (bind c_9_100_0.down c_9_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_103 : PLift (many 9 103 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_103 : Rows 9 103 105 := block c_9_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_105_0 : PLift (cut 9 105 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_105_1 : PLift (rest 9 105 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_105 : Rows 9 105 106 := single (bind c_9_105_0.down c_9_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_8_0 : PLift (cut 10 8 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_8_1 : PLift (rest 10 8 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_8 : Rows 10 8 9 := single (bind c_10_8_0.down c_10_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_15_0 : PLift (cut 10 15 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_15_1 : PLift (rest 10 15 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_15 : Rows 10 15 16 := single (bind c_10_15_0.down c_10_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_36_0 : PLift (cut 10 36 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_36_1 : PLift (rest 10 36 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_36 : Rows 10 36 37 := single (bind c_10_36_0.down c_10_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_40_0 : PLift (cut 10 40 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_40_1 : PLift (rest 10 40 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_40 : Rows 10 40 41 := single (bind c_10_40_0.down c_10_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_42_0 : PLift (cut 10 42 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_42_1 : PLift (cut 10 42 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_42_2 : PLift (cut 10 42 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_42_3 : PLift (rest 10 42 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_42 : Rows 10 42 43 := single (bind c_10_42_0.down (bind c_10_42_1.down (bind c_10_42_2.down c_10_42_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_48_0 : PLift (cut 10 48 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_48_1 : PLift (cut 10 48 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_48_2 : PLift (cut 10 48 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_48_3 : PLift (cut 10 48 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_48_4 : PLift (rest 10 48 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_48 : Rows 10 48 49 := single (bind c_10_48_0.down (bind c_10_48_1.down (bind c_10_48_2.down (bind c_10_48_3.down c_10_48_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_60_0 : PLift (cut 10 60 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_60_1 : PLift (cut 10 60 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_60_2 : PLift (cut 10 60 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_60_3 : PLift (cut 10 60 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_60_4 : PLift (cut 10 60 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_60_5 : PLift (rest 10 60 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_60 : Rows 10 60 61 := single (bind c_10_60_0.down (bind c_10_60_1.down (bind c_10_60_2.down (bind c_10_60_3.down (bind c_10_60_4.down c_10_60_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_66_0 : PLift (cut 10 66 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_66_1 : PLift (cut 10 66 3 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_66_2 : PLift (cut 10 66 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_66_3 : PLift (rest 10 66 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_66 : Rows 10 66 67 := single (bind c_10_66_0.down (bind c_10_66_1.down (bind c_10_66_2.down c_10_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_104 : PLift (many 10 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_104 : Rows 10 104 105 := block c_10_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_23_0 : PLift (cut 11 23 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_23_1 : PLift (rest 11 23 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_23 : Rows 11 23 24 := single (bind c_11_23_0.down c_11_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_24 : PLift (many 11 24 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_24 : Rows 11 24 27 := block c_11_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_61 : PLift (many 11 61 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_61 : Rows 11 61 65 := block c_11_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_68_0 : PLift (cut 11 68 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_68_1 : PLift (cut 11 68 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_68_2 : PLift (rest 11 68 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_68 : Rows 11 68 69 := single (bind c_11_68_0.down (bind c_11_68_1.down c_11_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_12_0 : PLift (cut 12 12 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_12_1 : PLift (rest 12 12 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_12 : Rows 12 12 13 := single (bind c_12_12_0.down c_12_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_34_0 : PLift (cut 12 34 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_34_1 : PLift (cut 12 34 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_34_2 : PLift (cut 12 34 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_34_3 : PLift (cut 12 34 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_34_4 : PLift (rest 12 34 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_34 : Rows 12 34 35 := single (bind c_12_34_0.down (bind c_12_34_1.down (bind c_12_34_2.down (bind c_12_34_3.down c_12_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_49_0 : PLift (cut 12 49 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_49_1 : PLift (cut 12 49 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_49_2 : PLift (cut 12 49 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_49_3 : PLift (rest 12 49 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_49 : Rows 12 49 50 := single (bind c_12_49_0.down (bind c_12_49_1.down (bind c_12_49_2.down c_12_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_96 : PLift (many 12 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_96 : Rows 12 96 97 := block c_12_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_0 : PLift (cut 13 5 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_1 : PLift (cut 13 5 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_2 : PLift (cut 13 5 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_3 : PLift (cut 13 5 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_4 : PLift (cut 13 5 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_5 : PLift (cut 13 5 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_6 : PLift (cut 13 5 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_7 : PLift (cut 13 5 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_8 : PLift (cut 13 5 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_9 : PLift (cut 13 5 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_10 : PLift (cut 13 5 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_5_11 : PLift (rest 13 5 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_5 : Rows 13 5 6 := single (bind c_13_5_0.down (bind c_13_5_1.down (bind c_13_5_2.down (bind c_13_5_3.down (bind c_13_5_4.down (bind c_13_5_5.down (bind c_13_5_6.down (bind c_13_5_7.down (bind c_13_5_8.down (bind c_13_5_9.down (bind c_13_5_10.down c_13_5_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_0 : PLift (cut 13 31 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_1 : PLift (cut 13 31 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_2 : PLift (cut 13 31 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_3 : PLift (cut 13 31 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_4 : PLift (cut 13 31 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_5 : PLift (cut 13 31 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_6 : PLift (cut 13 31 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_7 : PLift (cut 13 31 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_8 : PLift (cut 13 31 30 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_9 : PLift (cut 13 31 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_31_10 : PLift (rest 13 31 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_31 : Rows 13 31 32 := single (bind c_13_31_0.down (bind c_13_31_1.down (bind c_13_31_2.down (bind c_13_31_3.down (bind c_13_31_4.down (bind c_13_31_5.down (bind c_13_31_6.down (bind c_13_31_7.down (bind c_13_31_8.down (bind c_13_31_9.down c_13_31_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_36_0 : PLift (cut 13 36 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_36_1 : PLift (cut 13 36 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_36_2 : PLift (cut 13 36 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_36_3 : PLift (rest 13 36 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_36 : Rows 13 36 37 := single (bind c_13_36_0.down (bind c_13_36_1.down (bind c_13_36_2.down c_13_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_74 : PLift (many 13 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_74 : Rows 13 74 75 := block c_13_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_83 : PLift (many 13 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_83 : Rows 13 83 84 := block c_13_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_84_0 : PLift (cut 13 84 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_84_1 : PLift (rest 13 84 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_84 : Rows 13 84 85 := single (bind c_13_84_0.down c_13_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_39_0 : PLift (cut 14 39 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_39_1 : PLift (cut 14 39 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_39_2 : PLift (rest 14 39 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_39 : Rows 14 39 40 := single (bind c_14_39_0.down (bind c_14_39_1.down c_14_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_46 : PLift (many 14 46 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_46 : Rows 14 46 52 := block c_14_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_64 : PLift (many 14 64 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_64 : Rows 14 64 65 := block c_14_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_26_0 : PLift (cut 15 26 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_26_1 : PLift (cut 15 26 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_26_2 : PLift (cut 15 26 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_26_3 : PLift (cut 15 26 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_26_4 : PLift (rest 15 26 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_26 : Rows 15 26 27 := single (bind c_15_26_0.down (bind c_15_26_1.down (bind c_15_26_2.down (bind c_15_26_3.down c_15_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_29_0 : PLift (cut 15 29 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_29_1 : PLift (cut 15 29 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_29_2 : PLift (cut 15 29 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_29_3 : PLift (cut 15 29 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_29_4 : PLift (cut 15 29 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_29_5 : PLift (rest 15 29 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_29 : Rows 15 29 30 := single (bind c_15_29_0.down (bind c_15_29_1.down (bind c_15_29_2.down (bind c_15_29_3.down (bind c_15_29_4.down c_15_29_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_45 : PLift (many 15 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_45 : Rows 15 45 47 := block c_15_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_47 : PLift (many 15 47 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_47 : Rows 15 47 53 := block c_15_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_66_0 : PLift (cut 15 66 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_66_1 : PLift (cut 15 66 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_66_2 : PLift (cut 15 66 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_66_3 : PLift (cut 15 66 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_66_4 : PLift (cut 15 66 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_66_5 : PLift (rest 15 66 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_66 : Rows 15 66 67 := single (bind c_15_66_0.down (bind c_15_66_1.down (bind c_15_66_2.down (bind c_15_66_3.down (bind c_15_66_4.down c_15_66_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_67_0 : PLift (cut 15 67 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_67_1 : PLift (cut 15 67 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_67_2 : PLift (cut 15 67 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_67_3 : PLift (rest 15 67 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_67 : Rows 15 67 68 := single (bind c_15_67_0.down (bind c_15_67_1.down (bind c_15_67_2.down c_15_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_85 : PLift (many 15 85 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_85 : Rows 15 85 89 := block c_15_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_18_0 : PLift (cut 16 18 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_18_1 : PLift (cut 16 18 30 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_18_2 : PLift (rest 16 18 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_18 : Rows 16 18 19 := single (bind c_16_18_0.down (bind c_16_18_1.down c_16_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_19_0 : PLift (cut 16 19 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_19_1 : PLift (cut 16 19 3 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_19_2 : PLift (rest 16 19 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_19 : Rows 16 19 20 := single (bind c_16_19_0.down (bind c_16_19_1.down c_16_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_25_0 : PLift (cut 16 25 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_25_1 : PLift (cut 16 25 26 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_25_2 : PLift (cut 16 25 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_25_3 : PLift (rest 16 25 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_25 : Rows 16 25 26 := single (bind c_16_25_0.down (bind c_16_25_1.down (bind c_16_25_2.down c_16_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_29_0 : PLift (cut 16 29 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_29_1 : PLift (rest 16 29 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_29 : Rows 16 29 30 := single (bind c_16_29_0.down c_16_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_44_0 : PLift (cut 16 44 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_44_1 : PLift (rest 16 44 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_44 : Rows 16 44 45 := single (bind c_16_44_0.down c_16_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_53_0 : PLift (cut 16 53 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_53_1 : PLift (rest 16 53 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_53 : Rows 16 53 54 := single (bind c_16_53_0.down c_16_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_54_0 : PLift (cut 16 54 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_54_1 : PLift (rest 16 54 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_54 : Rows 16 54 55 := single (bind c_16_54_0.down c_16_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_85 : PLift (many 16 85 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_85 : Rows 16 85 88 := block c_16_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_97_0 : PLift (cut 16 97 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_97_1 : PLift (rest 16 97 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_97 : Rows 16 97 98 := single (bind c_16_97_0.down c_16_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_12 : PLift (many 17 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_12 : Rows 17 12 13 := block c_17_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_18_0 : PLift (cut 17 18 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_18_1 : PLift (cut 17 18 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_18_2 : PLift (cut 17 18 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_18_3 : PLift (cut 17 18 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_18_4 : PLift (cut 17 18 22 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_18_5 : PLift (rest 17 18 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_18 : Rows 17 18 19 := single (bind c_17_18_0.down (bind c_17_18_1.down (bind c_17_18_2.down (bind c_17_18_3.down (bind c_17_18_4.down c_17_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_42_0 : PLift (cut 17 42 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_42_1 : PLift (cut 17 42 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_42_2 : PLift (rest 17 42 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_42 : Rows 17 42 43 := single (bind c_17_42_0.down (bind c_17_42_1.down c_17_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_70 : PLift (many 17 70 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_70 : Rows 17 70 72 := block c_17_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_85_0 : PLift (cut 17 85 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_85_1 : PLift (rest 17 85 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_85 : Rows 17 85 86 := single (bind c_17_85_0.down c_17_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_104 : PLift (many 17 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_104 : Rows 17 104 105 := block c_17_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_3_0 : PLift (cut 18 3 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_3_1 : PLift (cut 18 3 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_3_2 : PLift (cut 18 3 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_3_3 : PLift (rest 18 3 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_3 : Rows 18 3 4 := single (bind c_18_3_0.down (bind c_18_3_1.down (bind c_18_3_2.down c_18_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_10_0 : PLift (cut 18 10 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_10_1 : PLift (cut 18 10 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_10_2 : PLift (cut 18 10 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_10_3 : PLift (cut 18 10 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_10_4 : PLift (cut 18 10 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_10_5 : PLift (cut 18 10 25 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_10_6 : PLift (rest 18 10 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_10 : Rows 18 10 11 := single (bind c_18_10_0.down (bind c_18_10_1.down (bind c_18_10_2.down (bind c_18_10_3.down (bind c_18_10_4.down (bind c_18_10_5.down c_18_10_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_16_0 : PLift (cut 18 16 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_16_1 : PLift (rest 18 16 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_16 : Rows 18 16 17 := single (bind c_18_16_0.down c_18_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_34_0 : PLift (cut 18 34 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_34_1 : PLift (cut 18 34 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_34_2 : PLift (rest 18 34 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_34 : Rows 18 34 35 := single (bind c_18_34_0.down (bind c_18_34_1.down c_18_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_42 : PLift (many 18 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_42 : Rows 18 42 43 := block c_18_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_46 : PLift (many 18 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_46 : Rows 18 46 47 := block c_18_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_76 : PLift (many 18 76 15 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_76 : Rows 18 76 91 := block c_18_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_0 : PLift (cut 19 21 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_1 : PLift (cut 19 21 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_2 : PLift (cut 19 21 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_3 : PLift (cut 19 21 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_4 : PLift (cut 19 21 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_5 : PLift (cut 19 21 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_6 : PLift (cut 19 21 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_7 : PLift (cut 19 21 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_21_8 : PLift (rest 19 21 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_21 : Rows 19 21 22 := single (bind c_19_21_0.down (bind c_19_21_1.down (bind c_19_21_2.down (bind c_19_21_3.down (bind c_19_21_4.down (bind c_19_21_5.down (bind c_19_21_6.down (bind c_19_21_7.down c_19_21_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_26 : PLift (many 19 26 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_26 : Rows 19 26 27 := block c_19_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_33 : PLift (many 19 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_33 : Rows 19 33 34 := block c_19_33.down

end KThree.SupportBatch3
