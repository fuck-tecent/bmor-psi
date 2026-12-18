import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_10_0 : PLift (cut 34 10 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_10_1 : PLift (cut 34 10 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_10_2 : PLift (cut 34 10 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_10_3 : PLift (cut 34 10 25 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_10_4 : PLift (rest 34 10 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_10 : Rows 34 10 11 := single (bind c_34_10_0.down (bind c_34_10_1.down (bind c_34_10_2.down (bind c_34_10_3.down c_34_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_29_0 : PLift (cut 34 29 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_29_1 : PLift (cut 34 29 26 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_29_2 : PLift (cut 34 29 36 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_29_3 : PLift (rest 34 29 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_29 : Rows 34 29 30 := single (bind c_34_29_0.down (bind c_34_29_1.down (bind c_34_29_2.down c_34_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_32_0 : PLift (cut 34 32 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_32_1 : PLift (cut 34 32 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_32_2 : PLift (cut 34 32 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_32_3 : PLift (rest 34 32 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_32 : Rows 34 32 33 := single (bind c_34_32_0.down (bind c_34_32_1.down (bind c_34_32_2.down c_34_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_50 : PLift (many 34 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_50 : Rows 34 50 51 := block c_34_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_59_0 : PLift (cut 34 59 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_59_1 : PLift (cut 34 59 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_59_2 : PLift (cut 34 59 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_59_3 : PLift (rest 34 59 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_59 : Rows 34 59 60 := single (bind c_34_59_0.down (bind c_34_59_1.down (bind c_34_59_2.down c_34_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_67_0 : PLift (cut 34 67 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_67_1 : PLift (cut 34 67 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_67_2 : PLift (cut 34 67 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_67_3 : PLift (rest 34 67 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_67 : Rows 34 67 68 := single (bind c_34_67_0.down (bind c_34_67_1.down (bind c_34_67_2.down c_34_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_94_0 : PLift (cut 34 94 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_94_1 : PLift (rest 34 94 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_94 : Rows 34 94 95 := single (bind c_34_94_0.down c_34_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_14_0 : PLift (cut 35 14 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_14_1 : PLift (rest 35 14 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_14 : Rows 35 14 15 := single (bind c_35_14_0.down c_35_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_40_0 : PLift (cut 35 40 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_40_1 : PLift (rest 35 40 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_40 : Rows 35 40 41 := single (bind c_35_40_0.down c_35_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_66_0 : PLift (cut 35 66 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_66_1 : PLift (cut 35 66 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_66_2 : PLift (cut 35 66 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_66_3 : PLift (cut 35 66 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_66_4 : PLift (rest 35 66 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_66 : Rows 35 66 67 := single (bind c_35_66_0.down (bind c_35_66_1.down (bind c_35_66_2.down (bind c_35_66_3.down c_35_66_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_79 : PLift (many 35 79 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_79 : Rows 35 79 80 := block c_35_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_10_0 : PLift (cut 36 10 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_10_1 : PLift (cut 36 10 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_10_2 : PLift (cut 36 10 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_10_3 : PLift (rest 36 10 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_10 : Rows 36 10 11 := single (bind c_36_10_0.down (bind c_36_10_1.down (bind c_36_10_2.down c_36_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_41_0 : PLift (cut 36 41 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_41_1 : PLift (cut 36 41 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_41_2 : PLift (cut 36 41 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_41_3 : PLift (rest 36 41 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_41 : Rows 36 41 42 := single (bind c_36_41_0.down (bind c_36_41_1.down (bind c_36_41_2.down c_36_41_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_44_0 : PLift (cut 36 44 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_44_1 : PLift (rest 36 44 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_44 : Rows 36 44 45 := single (bind c_36_44_0.down c_36_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_67_0 : PLift (cut 36 67 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_67_1 : PLift (rest 36 67 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_67 : Rows 36 67 68 := single (bind c_36_67_0.down c_36_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_0 : PLift (cut 36 69 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_1 : PLift (cut 36 69 1 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_2 : PLift (cut 36 69 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_3 : PLift (cut 36 69 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_4 : PLift (cut 36 69 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_5 : PLift (cut 36 69 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_6 : PLift (cut 36 69 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_7 : PLift (cut 36 69 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_8 : PLift (cut 36 69 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_9 : PLift (cut 36 69 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_69_10 : PLift (rest 36 69 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_69 : Rows 36 69 70 := single (bind c_36_69_0.down (bind c_36_69_1.down (bind c_36_69_2.down (bind c_36_69_3.down (bind c_36_69_4.down (bind c_36_69_5.down (bind c_36_69_6.down (bind c_36_69_7.down (bind c_36_69_8.down (bind c_36_69_9.down c_36_69_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_106 : PLift (many 36 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_106 : Rows 36 106 107 := block c_36_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_114_0 : PLift (cut 36 114 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_114_1 : PLift (rest 36 114 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_114 : Rows 36 114 115 := single (bind c_36_114_0.down c_36_114_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_22_0 : PLift (cut 37 22 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_22_1 : PLift (cut 37 22 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_22_2 : PLift (cut 37 22 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_22_3 : PLift (cut 37 22 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_22_4 : PLift (cut 37 22 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_22_5 : PLift (cut 37 22 33 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_22_6 : PLift (rest 37 22 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_22 : Rows 37 22 23 := single (bind c_37_22_0.down (bind c_37_22_1.down (bind c_37_22_2.down (bind c_37_22_3.down (bind c_37_22_4.down (bind c_37_22_5.down c_37_22_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_28_0 : PLift (cut 37 28 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_28_1 : PLift (cut 37 28 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_28_2 : PLift (cut 37 28 37 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_28_3 : PLift (cut 37 28 44 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_28_4 : PLift (rest 37 28 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_28 : Rows 37 28 29 := single (bind c_37_28_0.down (bind c_37_28_1.down (bind c_37_28_2.down (bind c_37_28_3.down c_37_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_31_0 : PLift (cut 37 31 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_31_1 : PLift (cut 37 31 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_31_2 : PLift (cut 37 31 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_31_3 : PLift (cut 37 31 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_31_4 : PLift (cut 37 31 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_31_5 : PLift (cut 37 31 37 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_31_6 : PLift (rest 37 31 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_31 : Rows 37 31 32 := single (bind c_37_31_0.down (bind c_37_31_1.down (bind c_37_31_2.down (bind c_37_31_3.down (bind c_37_31_4.down (bind c_37_31_5.down c_37_31_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_40_0 : PLift (cut 37 40 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_40_1 : PLift (rest 37 40 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_40 : Rows 37 40 41 := single (bind c_37_40_0.down c_37_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_58_0 : PLift (cut 37 58 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_58_1 : PLift (cut 37 58 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_58_2 : PLift (cut 37 58 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_58_3 : PLift (cut 37 58 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_58_4 : PLift (rest 37 58 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_58 : Rows 37 58 59 := single (bind c_37_58_0.down (bind c_37_58_1.down (bind c_37_58_2.down (bind c_37_58_3.down c_37_58_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_62_0 : PLift (cut 37 62 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_62_1 : PLift (cut 37 62 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_62_2 : PLift (cut 37 62 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_62_3 : PLift (cut 37 62 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_62_4 : PLift (cut 37 62 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_62_5 : PLift (cut 37 62 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_62_6 : PLift (rest 37 62 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_62 : Rows 37 62 63 := single (bind c_37_62_0.down (bind c_37_62_1.down (bind c_37_62_2.down (bind c_37_62_3.down (bind c_37_62_4.down (bind c_37_62_5.down c_37_62_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_70_0 : PLift (cut 37 70 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_70_1 : PLift (cut 37 70 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_70_2 : PLift (cut 37 70 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_70_3 : PLift (cut 37 70 16 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_70_4 : PLift (cut 37 70 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_70_5 : PLift (cut 37 70 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_70_6 : PLift (rest 37 70 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_70 : Rows 37 70 71 := single (bind c_37_70_0.down (bind c_37_70_1.down (bind c_37_70_2.down (bind c_37_70_3.down (bind c_37_70_4.down (bind c_37_70_5.down c_37_70_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_0 : PLift (cut 37 73 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_1 : PLift (cut 37 73 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_2 : PLift (cut 37 73 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_3 : PLift (cut 37 73 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_4 : PLift (cut 37 73 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_5 : PLift (cut 37 73 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_6 : PLift (cut 37 73 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_7 : PLift (cut 37 73 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_8 : PLift (cut 37 73 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_9 : PLift (cut 37 73 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_73_10 : PLift (rest 37 73 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_73 : Rows 37 73 74 := single (bind c_37_73_0.down (bind c_37_73_1.down (bind c_37_73_2.down (bind c_37_73_3.down (bind c_37_73_4.down (bind c_37_73_5.down (bind c_37_73_6.down (bind c_37_73_7.down (bind c_37_73_8.down (bind c_37_73_9.down c_37_73_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_81_0 : PLift (cut 37 81 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_81_1 : PLift (rest 37 81 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_81 : Rows 37 81 82 := single (bind c_37_81_0.down c_37_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_94 : PLift (many 37 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_94 : Rows 37 94 95 := block c_37_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_0 : PLift (cut 38 10 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_1 : PLift (cut 38 10 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_2 : PLift (cut 38 10 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_3 : PLift (cut 38 10 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_4 : PLift (cut 38 10 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_5 : PLift (cut 38 10 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_6 : PLift (cut 38 10 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_10_7 : PLift (rest 38 10 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_10 : Rows 38 10 11 := single (bind c_38_10_0.down (bind c_38_10_1.down (bind c_38_10_2.down (bind c_38_10_3.down (bind c_38_10_4.down (bind c_38_10_5.down (bind c_38_10_6.down c_38_10_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_22_0 : PLift (cut 38 22 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_22_1 : PLift (cut 38 22 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_22_2 : PLift (cut 38 22 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_22_3 : PLift (cut 38 22 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_22_4 : PLift (cut 38 22 26 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_22_5 : PLift (rest 38 22 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_22 : Rows 38 22 23 := single (bind c_38_22_0.down (bind c_38_22_1.down (bind c_38_22_2.down (bind c_38_22_3.down (bind c_38_22_4.down c_38_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_27_0 : PLift (cut 38 27 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_27_1 : PLift (cut 38 27 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_27_2 : PLift (cut 38 27 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_27_3 : PLift (cut 38 27 27 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_27_4 : PLift (rest 38 27 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_27 : Rows 38 27 28 := single (bind c_38_27_0.down (bind c_38_27_1.down (bind c_38_27_2.down (bind c_38_27_3.down c_38_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_35 : PLift (many 38 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_35 : Rows 38 35 36 := block c_38_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_62_0 : PLift (cut 38 62 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_62_1 : PLift (cut 38 62 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_62_2 : PLift (cut 38 62 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_62_3 : PLift (cut 38 62 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_62_4 : PLift (cut 38 62 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_62_5 : PLift (cut 38 62 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_62_6 : PLift (rest 38 62 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_62 : Rows 38 62 63 := single (bind c_38_62_0.down (bind c_38_62_1.down (bind c_38_62_2.down (bind c_38_62_3.down (bind c_38_62_4.down (bind c_38_62_5.down c_38_62_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_82 : PLift (many 38 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_82 : Rows 38 82 84 := block c_38_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_85_0 : PLift (cut 38 85 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_85_1 : PLift (rest 38 85 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_85 : Rows 38 85 86 := single (bind c_38_85_0.down c_38_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_94_0 : PLift (cut 38 94 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_94_1 : PLift (rest 38 94 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_94 : Rows 38 94 95 := single (bind c_38_94_0.down c_38_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_113_0 : PLift (cut 38 113 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_113_1 : PLift (cut 38 113 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_113_2 : PLift (rest 38 113 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_113 : Rows 38 113 114 := single (bind c_38_113_0.down (bind c_38_113_1.down c_38_113_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_1_0 : PLift (cut 39 1 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_1_1 : PLift (cut 39 1 21 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_1_2 : PLift (rest 39 1 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_1 : Rows 39 1 2 := single (bind c_39_1_0.down (bind c_39_1_1.down c_39_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_6 : PLift (many 39 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_6 : Rows 39 6 7 := block c_39_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_7 : PLift (many 39 7 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_7 : Rows 39 7 9 := block c_39_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_16_0 : PLift (cut 39 16 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_16_1 : PLift (cut 39 16 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_16_2 : PLift (cut 39 16 24 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_16_3 : PLift (rest 39 16 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_16 : Rows 39 16 17 := single (bind c_39_16_0.down (bind c_39_16_1.down (bind c_39_16_2.down c_39_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_17_0 : PLift (cut 39 17 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_17_1 : PLift (cut 39 17 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_17_2 : PLift (rest 39 17 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_17 : Rows 39 17 18 := single (bind c_39_17_0.down (bind c_39_17_1.down c_39_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_18_0 : PLift (cut 39 18 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_18_1 : PLift (cut 39 18 25 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_18_2 : PLift (cut 39 18 36 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_18_3 : PLift (rest 39 18 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_18 : Rows 39 18 19 := single (bind c_39_18_0.down (bind c_39_18_1.down (bind c_39_18_2.down c_39_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_38_0 : PLift (cut 39 38 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_38_1 : PLift (cut 39 38 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_38_2 : PLift (cut 39 38 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_38_3 : PLift (cut 39 38 28 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_38_4 : PLift (cut 39 38 34 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_38_5 : PLift (cut 39 38 45 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_38_6 : PLift (rest 39 38 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_38 : Rows 39 38 39 := single (bind c_39_38_0.down (bind c_39_38_1.down (bind c_39_38_2.down (bind c_39_38_3.down (bind c_39_38_4.down (bind c_39_38_5.down c_39_38_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_64 : PLift (many 39 64 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_64 : Rows 39 64 65 := block c_39_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_77 : PLift (many 39 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_77 : Rows 39 77 78 := block c_39_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_97_0 : PLift (cut 39 97 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_97_1 : PLift (rest 39 97 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_97 : Rows 39 97 98 := single (bind c_39_97_0.down c_39_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_101_0 : PLift (cut 39 101 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_101_1 : PLift (rest 39 101 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_101 : Rows 39 101 102 := single (bind c_39_101_0.down c_39_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_41_0 : PLift (cut 40 41 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_41_1 : PLift (rest 40 41 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_41 : Rows 40 41 42 := single (bind c_40_41_0.down c_40_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_47_0 : PLift (cut 40 47 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_47_1 : PLift (rest 40 47 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_47 : Rows 40 47 48 := single (bind c_40_47_0.down c_40_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_48_0 : PLift (cut 40 48 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_48_1 : PLift (cut 40 48 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_48_2 : PLift (rest 40 48 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_48 : Rows 40 48 49 := single (bind c_40_48_0.down (bind c_40_48_1.down c_40_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_61_0 : PLift (cut 40 61 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_61_1 : PLift (cut 40 61 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_61_2 : PLift (cut 40 61 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_61_3 : PLift (rest 40 61 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_61 : Rows 40 61 62 := single (bind c_40_61_0.down (bind c_40_61_1.down (bind c_40_61_2.down c_40_61_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_62_0 : PLift (cut 40 62 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_62_1 : PLift (cut 40 62 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_62_2 : PLift (cut 40 62 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_62_3 : PLift (cut 40 62 14 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_62_4 : PLift (rest 40 62 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_62 : Rows 40 62 63 := single (bind c_40_62_0.down (bind c_40_62_1.down (bind c_40_62_2.down (bind c_40_62_3.down c_40_62_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_76_0 : PLift (cut 40 76 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_76_1 : PLift (cut 40 76 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_76_2 : PLift (rest 40 76 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_76 : Rows 40 76 77 := single (bind c_40_76_0.down (bind c_40_76_1.down c_40_76_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_78_0 : PLift (cut 40 78 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_78_1 : PLift (rest 40 78 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_78 : Rows 40 78 79 := single (bind c_40_78_0.down c_40_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_4_0 : PLift (cut 41 4 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_4_1 : PLift (cut 41 4 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_4_2 : PLift (rest 41 4 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_4 : Rows 41 4 5 := single (bind c_41_4_0.down (bind c_41_4_1.down c_41_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_42_0 : PLift (cut 41 42 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_42_1 : PLift (cut 41 42 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_42_2 : PLift (rest 41 42 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_42 : Rows 41 42 43 := single (bind c_41_42_0.down (bind c_41_42_1.down c_41_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_58_0 : PLift (cut 41 58 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_58_1 : PLift (cut 41 58 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_58_2 : PLift (rest 41 58 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_58 : Rows 41 58 59 := single (bind c_41_58_0.down (bind c_41_58_1.down c_41_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_62_0 : PLift (cut 41 62 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_62_1 : PLift (rest 41 62 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_62 : Rows 41 62 63 := single (bind c_41_62_0.down c_41_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_67_0 : PLift (cut 41 67 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_67_1 : PLift (cut 41 67 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_67_2 : PLift (rest 41 67 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_67 : Rows 41 67 68 := single (bind c_41_67_0.down (bind c_41_67_1.down c_41_67_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_69 : PLift (many 41 69 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_69 : Rows 41 69 70 := block c_41_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_71_0 : PLift (cut 41 71 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_71_1 : PLift (cut 41 71 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_71_2 : PLift (cut 41 71 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_71_3 : PLift (cut 41 71 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_71_4 : PLift (rest 41 71 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_71 : Rows 41 71 72 := single (bind c_41_71_0.down (bind c_41_71_1.down (bind c_41_71_2.down (bind c_41_71_3.down c_41_71_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_75_0 : PLift (cut 41 75 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_75_1 : PLift (rest 41 75 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_75 : Rows 41 75 76 := single (bind c_41_75_0.down c_41_75_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_92 : PLift (many 41 92 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_92 : Rows 41 92 94 := block c_41_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_107_0 : PLift (cut 41 107 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_107_1 : PLift (rest 41 107 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_107 : Rows 41 107 108 := single (bind c_41_107_0.down c_41_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_4_0 : PLift (cut 42 4 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_4_1 : PLift (rest 42 4 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_4 : Rows 42 4 5 := single (bind c_42_4_0.down c_42_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_70_0 : PLift (cut 42 70 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_70_1 : PLift (cut 42 70 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_70_2 : PLift (cut 42 70 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_70_3 : PLift (cut 42 70 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_70_4 : PLift (cut 42 70 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_70_5 : PLift (rest 42 70 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_70 : Rows 42 70 71 := single (bind c_42_70_0.down (bind c_42_70_1.down (bind c_42_70_2.down (bind c_42_70_3.down (bind c_42_70_4.down c_42_70_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_86 : PLift (many 42 86 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_86 : Rows 42 86 88 := block c_42_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_99 : PLift (many 42 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_99 : Rows 42 99 100 := block c_42_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_105 : PLift (many 42 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_105 : Rows 42 105 106 := block c_42_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_108 : PLift (many 42 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_108 : Rows 42 108 109 := block c_42_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_5_0 : PLift (cut 43 5 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_5_1 : PLift (cut 43 5 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_5_2 : PLift (rest 43 5 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_5 : Rows 43 5 6 := single (bind c_43_5_0.down (bind c_43_5_1.down c_43_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_17_0 : PLift (cut 43 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_17_1 : PLift (cut 43 17 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_17_2 : PLift (cut 43 17 25 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_17_3 : PLift (rest 43 17 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_17 : Rows 43 17 18 := single (bind c_43_17_0.down (bind c_43_17_1.down (bind c_43_17_2.down c_43_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_39_0 : PLift (cut 43 39 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_39_1 : PLift (cut 43 39 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_39_2 : PLift (cut 43 39 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_39_3 : PLift (cut 43 39 41 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_39_4 : PLift (rest 43 39 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_39 : Rows 43 39 40 := single (bind c_43_39_0.down (bind c_43_39_1.down (bind c_43_39_2.down (bind c_43_39_3.down c_43_39_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_43 : PLift (many 43 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_43 : Rows 43 43 44 := block c_43_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_71_0 : PLift (cut 43 71 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_71_1 : PLift (cut 43 71 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_71_2 : PLift (rest 43 71 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_71 : Rows 43 71 72 := single (bind c_43_71_0.down (bind c_43_71_1.down c_43_71_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_107 : PLift (many 43 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_107 : Rows 43 107 108 := block c_43_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_119 : PLift (many 43 119 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_119 : Rows 43 119 154 := block c_43_119.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_10_0 : PLift (cut 44 10 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_10_1 : PLift (cut 44 10 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_10_2 : PLift (cut 44 10 25 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_10_3 : PLift (rest 44 10 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_10 : Rows 44 10 11 := single (bind c_44_10_0.down (bind c_44_10_1.down (bind c_44_10_2.down c_44_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_20_0 : PLift (cut 44 20 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_20_1 : PLift (cut 44 20 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_20_2 : PLift (cut 44 20 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_20_3 : PLift (cut 44 20 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_20_4 : PLift (cut 44 20 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_20_5 : PLift (rest 44 20 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_20 : Rows 44 20 21 := single (bind c_44_20_0.down (bind c_44_20_1.down (bind c_44_20_2.down (bind c_44_20_3.down (bind c_44_20_4.down c_44_20_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_24 : PLift (many 44 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_24 : Rows 44 24 25 := block c_44_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_30_0 : PLift (cut 44 30 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_30_1 : PLift (rest 44 30 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_30 : Rows 44 30 31 := single (bind c_44_30_0.down c_44_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_43_0 : PLift (cut 44 43 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_43_1 : PLift (cut 44 43 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_43_2 : PLift (rest 44 43 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_43 : Rows 44 43 44 := single (bind c_44_43_0.down (bind c_44_43_1.down c_44_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_48_0 : PLift (cut 44 48 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_48_1 : PLift (cut 44 48 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_48_2 : PLift (rest 44 48 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_48 : Rows 44 48 49 := single (bind c_44_48_0.down (bind c_44_48_1.down c_44_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_55 : PLift (many 44 55 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_55 : Rows 44 55 58 := block c_44_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_78 : PLift (many 44 78 74 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_78 : Rows 44 78 152 := block c_44_78.down

end KThree.SupportBatch3
