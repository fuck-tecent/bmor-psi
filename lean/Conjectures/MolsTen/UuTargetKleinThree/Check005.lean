import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_5 : PLift (many 0 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_5 : Rows 0 5 6 := block c_0_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_59 : PLift (many 0 59 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_59 : Rows 0 59 63 := block c_0_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_4_0 : PLift (cut 1 4 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_4_1 : PLift (rest 1 4 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_4 : Rows 1 4 5 := single (bind c_1_4_0.down c_1_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_5_0 : PLift (cut 1 5 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_5_1 : PLift (rest 1 5 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_5 : Rows 1 5 6 := single (bind c_1_5_0.down c_1_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_53 : PLift (many 1 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_53 : Rows 1 53 54 := block c_1_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_54 : PLift (many 1 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_54 : Rows 1 54 55 := block c_1_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_70 : PLift (many 1 70 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_70 : Rows 1 70 74 := block c_1_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_9_0 : PLift (cut 2 9 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_9_1 : PLift (cut 2 9 11 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_9_2 : PLift (cut 2 9 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_9_3 : PLift (rest 2 9 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_9 : Rows 2 9 10 := single (bind c_2_9_0.down (bind c_2_9_1.down (bind c_2_9_2.down c_2_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_15 : PLift (many 2 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_15 : Rows 2 15 16 := block c_2_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_42 : PLift (many 2 42 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_42 : Rows 2 42 44 := block c_2_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_45_0 : PLift (cut 2 45 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_45_1 : PLift (rest 2 45 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_45 : Rows 2 45 46 := single (bind c_2_45_0.down c_2_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_55_0 : PLift (cut 2 55 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_55_1 : PLift (cut 2 55 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_55_2 : PLift (cut 2 55 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_55_3 : PLift (cut 2 55 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_55_4 : PLift (rest 2 55 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_55 : Rows 2 55 56 := single (bind c_2_55_0.down (bind c_2_55_1.down (bind c_2_55_2.down (bind c_2_55_3.down c_2_55_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_58_0 : PLift (cut 2 58 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_58_1 : PLift (rest 2 58 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_58 : Rows 2 58 59 := single (bind c_2_58_0.down c_2_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_97 : PLift (many 2 97 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_97 : Rows 2 97 132 := block c_2_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_18_0 : PLift (cut 3 18 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_18_1 : PLift (cut 3 18 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_18_2 : PLift (rest 3 18 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_18 : Rows 3 18 19 := single (bind c_3_18_0.down (bind c_3_18_1.down c_3_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_24 : PLift (many 3 24 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_24 : Rows 3 24 26 := block c_3_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_40 : PLift (many 3 40 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_40 : Rows 3 40 42 := block c_3_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_47_0 : PLift (cut 3 47 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_47_1 : PLift (rest 3 47 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_47 : Rows 3 47 48 := single (bind c_3_47_0.down c_3_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_17_0 : PLift (cut 4 17 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_17_1 : PLift (cut 4 17 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_17_2 : PLift (cut 4 17 19 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_17_3 : PLift (rest 4 17 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_17 : Rows 4 17 18 := single (bind c_4_17_0.down (bind c_4_17_1.down (bind c_4_17_2.down c_4_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_32 : PLift (many 4 32 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_32 : Rows 4 32 34 := block c_4_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_36_0 : PLift (cut 4 36 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_36_1 : PLift (cut 4 36 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_36_2 : PLift (rest 4 36 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_36 : Rows 4 36 37 := single (bind c_4_36_0.down (bind c_4_36_1.down c_4_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_37_0 : PLift (cut 4 37 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_37_1 : PLift (cut 4 37 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_37_2 : PLift (rest 4 37 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_37 : Rows 4 37 38 := single (bind c_4_37_0.down (bind c_4_37_1.down c_4_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_50_0 : PLift (cut 4 50 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_50_1 : PLift (cut 4 50 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_50_2 : PLift (cut 4 50 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_50_3 : PLift (rest 4 50 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_50 : Rows 4 50 51 := single (bind c_4_50_0.down (bind c_4_50_1.down (bind c_4_50_2.down c_4_50_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_59_0 : PLift (cut 4 59 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_59_1 : PLift (cut 4 59 3 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_59_2 : PLift (cut 4 59 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_59_3 : PLift (rest 4 59 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_59 : Rows 4 59 60 := single (bind c_4_59_0.down (bind c_4_59_1.down (bind c_4_59_2.down c_4_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_98_0 : PLift (cut 4 98 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_98_1 : PLift (rest 4 98 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_98 : Rows 4 98 99 := single (bind c_4_98_0.down c_4_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_57_0 : PLift (cut 5 57 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_57_1 : PLift (cut 5 57 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_57_2 : PLift (rest 5 57 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_57 : Rows 5 57 58 := single (bind c_5_57_0.down (bind c_5_57_1.down c_5_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_62_0 : PLift (cut 5 62 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_62_1 : PLift (cut 5 62 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_62_2 : PLift (rest 5 62 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_62 : Rows 5 62 63 := single (bind c_5_62_0.down (bind c_5_62_1.down c_5_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_67_0 : PLift (cut 5 67 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_67_1 : PLift (cut 5 67 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_67_2 : PLift (cut 5 67 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_67_3 : PLift (cut 5 67 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_67_4 : PLift (cut 5 67 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_67_5 : PLift (cut 5 67 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_67_6 : PLift (rest 5 67 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_67 : Rows 5 67 68 := single (bind c_5_67_0.down (bind c_5_67_1.down (bind c_5_67_2.down (bind c_5_67_3.down (bind c_5_67_4.down (bind c_5_67_5.down c_5_67_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_75_0 : PLift (cut 5 75 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_75_1 : PLift (rest 5 75 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_75 : Rows 5 75 76 := single (bind c_5_75_0.down c_5_75_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_83 : PLift (many 5 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_83 : Rows 5 83 84 := block c_5_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_97 : PLift (many 5 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_97 : Rows 5 97 98 := block c_5_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_98_0 : PLift (cut 5 98 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_98_1 : PLift (cut 5 98 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_98_2 : PLift (rest 5 98 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_98 : Rows 5 98 99 := single (bind c_5_98_0.down (bind c_5_98_1.down c_5_98_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_10_0 : PLift (cut 6 10 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_10_1 : PLift (cut 6 10 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_10_2 : PLift (cut 6 10 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_10_3 : PLift (cut 6 10 22 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_10_4 : PLift (rest 6 10 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_10 : Rows 6 10 11 := single (bind c_6_10_0.down (bind c_6_10_1.down (bind c_6_10_2.down (bind c_6_10_3.down c_6_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_14 : PLift (many 6 14 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_14 : Rows 6 14 16 := block c_6_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_19 : PLift (many 7 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_19 : Rows 7 19 20 := block c_7_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_0 : PLift (cut 7 28 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_1 : PLift (cut 7 28 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_2 : PLift (cut 7 28 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_3 : PLift (cut 7 28 17 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_4 : PLift (cut 7 28 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_5 : PLift (cut 7 28 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_6 : PLift (cut 7 28 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_7 : PLift (cut 7 28 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_8 : PLift (cut 7 28 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_28_9 : PLift (rest 7 28 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_28 : Rows 7 28 29 := single (bind c_7_28_0.down (bind c_7_28_1.down (bind c_7_28_2.down (bind c_7_28_3.down (bind c_7_28_4.down (bind c_7_28_5.down (bind c_7_28_6.down (bind c_7_28_7.down (bind c_7_28_8.down c_7_28_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_35_0 : PLift (cut 7 35 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_35_1 : PLift (cut 7 35 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_35_2 : PLift (rest 7 35 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_35 : Rows 7 35 36 := single (bind c_7_35_0.down (bind c_7_35_1.down c_7_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_52_0 : PLift (cut 7 52 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_52_1 : PLift (rest 7 52 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_52 : Rows 7 52 53 := single (bind c_7_52_0.down c_7_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_55 : PLift (many 7 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_55 : Rows 7 55 56 := block c_7_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_0 : PLift (cut 7 66 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_1 : PLift (cut 7 66 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_2 : PLift (cut 7 66 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_3 : PLift (cut 7 66 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_4 : PLift (cut 7 66 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_5 : PLift (cut 7 66 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_6 : PLift (cut 7 66 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_7 : PLift (cut 7 66 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_8 : PLift (cut 7 66 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_9 : PLift (cut 7 66 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_10 : PLift (cut 7 66 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_66_11 : PLift (rest 7 66 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_66 : Rows 7 66 67 := single (bind c_7_66_0.down (bind c_7_66_1.down (bind c_7_66_2.down (bind c_7_66_3.down (bind c_7_66_4.down (bind c_7_66_5.down (bind c_7_66_6.down (bind c_7_66_7.down (bind c_7_66_8.down (bind c_7_66_9.down (bind c_7_66_10.down c_7_66_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_85 : PLift (many 7 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_85 : Rows 7 85 86 := block c_7_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_91_0 : PLift (cut 7 91 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_91_1 : PLift (cut 7 91 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_91_2 : PLift (rest 7 91 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_91 : Rows 7 91 92 := single (bind c_7_91_0.down (bind c_7_91_1.down c_7_91_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_0 : PLift (cut 8 1 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_1 : PLift (cut 8 1 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_2 : PLift (cut 8 1 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_3 : PLift (cut 8 1 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_4 : PLift (cut 8 1 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_5 : PLift (cut 8 1 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_6 : PLift (cut 8 1 32 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_7 : PLift (cut 8 1 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_1_8 : PLift (rest 8 1 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_1 : Rows 8 1 2 := single (bind c_8_1_0.down (bind c_8_1_1.down (bind c_8_1_2.down (bind c_8_1_3.down (bind c_8_1_4.down (bind c_8_1_5.down (bind c_8_1_6.down (bind c_8_1_7.down c_8_1_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_4 : PLift (many 8 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_4 : Rows 8 4 5 := block c_8_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_13_0 : PLift (cut 8 13 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_13_1 : PLift (rest 8 13 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_13 : Rows 8 13 14 := single (bind c_8_13_0.down c_8_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_13_0 : PLift (cut 9 13 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_13_1 : PLift (rest 9 13 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_13 : Rows 9 13 14 := single (bind c_9_13_0.down c_9_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_33_0 : PLift (cut 9 33 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_33_1 : PLift (cut 9 33 15 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_33_2 : PLift (rest 9 33 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_33 : Rows 9 33 34 := single (bind c_9_33_0.down (bind c_9_33_1.down c_9_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_62_0 : PLift (cut 9 62 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_62_1 : PLift (rest 9 62 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_62 : Rows 9 62 63 := single (bind c_9_62_0.down c_9_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_85_0 : PLift (cut 9 85 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_85_1 : PLift (rest 9 85 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_85 : Rows 9 85 86 := single (bind c_9_85_0.down c_9_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_94 : PLift (many 9 94 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_94 : Rows 9 94 96 := block c_9_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_3_0 : PLift (cut 10 3 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_3_1 : PLift (rest 10 3 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_3 : Rows 10 3 4 := single (bind c_10_3_0.down c_10_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_4_0 : PLift (cut 10 4 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_4_1 : PLift (rest 10 4 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_4 : Rows 10 4 5 := single (bind c_10_4_0.down c_10_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_20 : PLift (many 10 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_20 : Rows 10 20 21 := block c_10_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_28_0 : PLift (cut 10 28 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_28_1 : PLift (cut 10 28 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_28_2 : PLift (cut 10 28 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_28_3 : PLift (rest 10 28 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_28 : Rows 10 28 29 := single (bind c_10_28_0.down (bind c_10_28_1.down (bind c_10_28_2.down c_10_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_41_0 : PLift (cut 10 41 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_41_1 : PLift (rest 10 41 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_41 : Rows 10 41 42 := single (bind c_10_41_0.down c_10_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_67_0 : PLift (cut 10 67 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_67_1 : PLift (rest 10 67 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_67 : Rows 10 67 68 := single (bind c_10_67_0.down c_10_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_87_0 : PLift (cut 10 87 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_87_1 : PLift (rest 10 87 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_87 : Rows 10 87 88 := single (bind c_10_87_0.down c_10_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_3_0 : PLift (cut 11 3 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_3_1 : PLift (rest 11 3 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_3 : Rows 11 3 4 := single (bind c_11_3_0.down c_11_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_5_0 : PLift (cut 11 5 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_5_1 : PLift (rest 11 5 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_5 : Rows 11 5 6 := single (bind c_11_5_0.down c_11_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_10_0 : PLift (cut 11 10 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_10_1 : PLift (rest 11 10 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_10 : Rows 11 10 11 := single (bind c_11_10_0.down c_11_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_13 : PLift (many 11 13 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_13 : Rows 11 13 15 := block c_11_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_39_0 : PLift (cut 11 39 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_39_1 : PLift (cut 11 39 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_39_2 : PLift (rest 11 39 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_39 : Rows 11 39 40 := single (bind c_11_39_0.down (bind c_11_39_1.down c_11_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_43 : PLift (many 11 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_43 : Rows 11 43 44 := block c_11_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_2_0 : PLift (cut 12 2 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_2_1 : PLift (rest 12 2 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_2 : Rows 12 2 3 := single (bind c_12_2_0.down c_12_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_17_0 : PLift (cut 12 17 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_17_1 : PLift (rest 12 17 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_17 : Rows 12 17 18 := single (bind c_12_17_0.down c_12_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_32 : PLift (many 12 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_32 : Rows 12 32 33 := block c_12_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_43 : PLift (many 12 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_43 : Rows 12 43 44 := block c_12_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_58_0 : PLift (cut 12 58 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_58_1 : PLift (cut 12 58 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_58_2 : PLift (rest 12 58 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_58 : Rows 12 58 59 := single (bind c_12_58_0.down (bind c_12_58_1.down c_12_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_62_0 : PLift (cut 12 62 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_62_1 : PLift (rest 12 62 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_62 : Rows 12 62 63 := single (bind c_12_62_0.down c_12_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_66_0 : PLift (cut 12 66 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_66_1 : PLift (cut 12 66 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_66_2 : PLift (rest 12 66 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_66 : Rows 12 66 67 := single (bind c_12_66_0.down (bind c_12_66_1.down c_12_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_67_0 : PLift (cut 12 67 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_67_1 : PLift (rest 12 67 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_67 : Rows 12 67 68 := single (bind c_12_67_0.down c_12_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_1 : PLift (many 13 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_1 : Rows 13 1 2 := block c_13_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_13_0 : PLift (cut 13 13 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_13_1 : PLift (cut 13 13 26 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_13_2 : PLift (rest 13 13 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_13 : Rows 13 13 14 := single (bind c_13_13_0.down (bind c_13_13_1.down c_13_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_23_0 : PLift (cut 13 23 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_23_1 : PLift (rest 13 23 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_23 : Rows 13 23 24 := single (bind c_13_23_0.down c_13_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_27 : PLift (many 13 27 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_27 : Rows 13 27 28 := block c_13_27.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_34_0 : PLift (cut 13 34 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_34_1 : PLift (rest 13 34 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_34 : Rows 13 34 35 := single (bind c_13_34_0.down c_13_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_56 : PLift (many 13 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_56 : Rows 13 56 57 := block c_13_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_76 : PLift (many 13 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_76 : Rows 13 76 77 := block c_13_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_0 : PLift (cut 14 21 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_1 : PLift (cut 14 21 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_2 : PLift (cut 14 21 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_3 : PLift (cut 14 21 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_4 : PLift (cut 14 21 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_5 : PLift (cut 14 21 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_6 : PLift (cut 14 21 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_21_7 : PLift (rest 14 21 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_21 : Rows 14 21 22 := single (bind c_14_21_0.down (bind c_14_21_1.down (bind c_14_21_2.down (bind c_14_21_3.down (bind c_14_21_4.down (bind c_14_21_5.down (bind c_14_21_6.down c_14_21_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_40 : PLift (many 14 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_40 : Rows 14 40 41 := block c_14_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_44_0 : PLift (cut 14 44 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_44_1 : PLift (rest 14 44 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_44 : Rows 14 44 45 := single (bind c_14_44_0.down c_14_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_69 : PLift (many 14 69 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_69 : Rows 14 69 75 := block c_14_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_86 : PLift (many 14 86 9 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_86 : Rows 14 86 95 := block c_14_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_97 : PLift (many 14 97 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_97 : Rows 14 97 136 := block c_14_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_8_0 : PLift (cut 15 8 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_8_1 : PLift (cut 15 8 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_8_2 : PLift (cut 15 8 12 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_8_3 : PLift (cut 15 8 27 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_8_4 : PLift (rest 15 8 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_8 : Rows 15 8 9 := single (bind c_15_8_0.down (bind c_15_8_1.down (bind c_15_8_2.down (bind c_15_8_3.down c_15_8_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_10_0 : PLift (cut 15 10 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_10_1 : PLift (cut 15 10 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_10_2 : PLift (cut 15 10 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_10_3 : PLift (cut 15 10 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_10_4 : PLift (cut 15 10 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_10_5 : PLift (cut 15 10 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_10_6 : PLift (rest 15 10 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_10 : Rows 15 10 11 := single (bind c_15_10_0.down (bind c_15_10_1.down (bind c_15_10_2.down (bind c_15_10_3.down (bind c_15_10_4.down (bind c_15_10_5.down c_15_10_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_16_0 : PLift (cut 15 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_16_1 : PLift (cut 15 16 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_16_2 : PLift (cut 15 16 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_16_3 : PLift (cut 15 16 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_16_4 : PLift (cut 15 16 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_16_5 : PLift (cut 15 16 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_16_6 : PLift (rest 15 16 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_16 : Rows 15 16 17 := single (bind c_15_16_0.down (bind c_15_16_1.down (bind c_15_16_2.down (bind c_15_16_3.down (bind c_15_16_4.down (bind c_15_16_5.down c_15_16_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_19_0 : PLift (cut 15 19 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_19_1 : PLift (cut 15 19 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_19_2 : PLift (cut 15 19 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_19_3 : PLift (cut 15 19 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_19_4 : PLift (cut 15 19 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_19_5 : PLift (rest 15 19 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_19 : Rows 15 19 20 := single (bind c_15_19_0.down (bind c_15_19_1.down (bind c_15_19_2.down (bind c_15_19_3.down (bind c_15_19_4.down c_15_19_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_27_0 : PLift (cut 15 27 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_27_1 : PLift (cut 15 27 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_27_2 : PLift (cut 15 27 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_27_3 : PLift (cut 15 27 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_27_4 : PLift (cut 15 27 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_27_5 : PLift (rest 15 27 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_27 : Rows 15 27 28 := single (bind c_15_27_0.down (bind c_15_27_1.down (bind c_15_27_2.down (bind c_15_27_3.down (bind c_15_27_4.down c_15_27_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_34 : PLift (many 15 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_34 : Rows 15 34 35 := block c_15_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_54_0 : PLift (cut 15 54 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_54_1 : PLift (cut 15 54 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_54_2 : PLift (cut 15 54 2 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_54_3 : PLift (rest 15 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_54 : Rows 15 54 55 := single (bind c_15_54_0.down (bind c_15_54_1.down (bind c_15_54_2.down c_15_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_89 : PLift (many 15 89 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_89 : Rows 15 89 95 := block c_15_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_33_0 : PLift (cut 16 33 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_33_1 : PLift (rest 16 33 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_33 : Rows 16 33 34 := single (bind c_16_33_0.down c_16_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_67 : PLift (many 16 67 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_67 : Rows 16 67 68 := block c_16_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_68_0 : PLift (cut 16 68 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_68_1 : PLift (cut 16 68 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_68_2 : PLift (cut 16 68 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_68_3 : PLift (rest 16 68 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_68 : Rows 16 68 69 := single (bind c_16_68_0.down (bind c_16_68_1.down (bind c_16_68_2.down c_16_68_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_3_0 : PLift (cut 17 3 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_3_1 : PLift (cut 17 3 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_3_2 : PLift (cut 17 3 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_3_3 : PLift (cut 17 3 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_3_4 : PLift (cut 17 3 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_3_5 : PLift (rest 17 3 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_3 : Rows 17 3 4 := single (bind c_17_3_0.down (bind c_17_3_1.down (bind c_17_3_2.down (bind c_17_3_3.down (bind c_17_3_4.down c_17_3_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_10_0 : PLift (cut 17 10 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_10_1 : PLift (cut 17 10 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_10_2 : PLift (cut 17 10 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_10_3 : PLift (rest 17 10 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_10 : Rows 17 10 11 := single (bind c_17_10_0.down (bind c_17_10_1.down (bind c_17_10_2.down c_17_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_24_0 : PLift (cut 17 24 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_24_1 : PLift (cut 17 24 13 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_24_2 : PLift (rest 17 24 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_24 : Rows 17 24 25 := single (bind c_17_24_0.down (bind c_17_24_1.down c_17_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_32_0 : PLift (cut 17 32 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_32_1 : PLift (rest 17 32 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_32 : Rows 17 32 33 := single (bind c_17_32_0.down c_17_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_54_0 : PLift (cut 17 54 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_54_1 : PLift (cut 17 54 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_54_2 : PLift (cut 17 54 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_54_3 : PLift (cut 17 54 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_54_4 : PLift (rest 17 54 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_54 : Rows 17 54 55 := single (bind c_17_54_0.down (bind c_17_54_1.down (bind c_17_54_2.down (bind c_17_54_3.down c_17_54_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_59 : PLift (many 17 59 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_59 : Rows 17 59 60 := block c_17_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_64_0 : PLift (cut 17 64 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_64_1 : PLift (cut 17 64 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_64_2 : PLift (cut 17 64 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_64_3 : PLift (cut 17 64 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_64_4 : PLift (rest 17 64 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_64 : Rows 17 64 65 := single (bind c_17_64_0.down (bind c_17_64_1.down (bind c_17_64_2.down (bind c_17_64_3.down c_17_64_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_86_0 : PLift (cut 17 86 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_86_1 : PLift (rest 17 86 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_86 : Rows 17 86 87 := single (bind c_17_86_0.down c_17_86_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_100_0 : PLift (cut 17 100 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_100_1 : PLift (rest 17 100 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_100 : Rows 17 100 101 := single (bind c_17_100_0.down c_17_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_8_0 : PLift (cut 18 8 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_8_1 : PLift (cut 18 8 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_8_2 : PLift (cut 18 8 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_8_3 : PLift (rest 18 8 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_8 : Rows 18 8 9 := single (bind c_18_8_0.down (bind c_18_8_1.down (bind c_18_8_2.down c_18_8_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_69 : PLift (many 18 69 7 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_69 : Rows 18 69 76 := block c_18_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_0_0 : PLift (cut 19 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_0_1 : PLift (cut 19 0 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_0_2 : PLift (cut 19 0 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_0_3 : PLift (cut 19 0 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_0_4 : PLift (rest 19 0 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_0 : Rows 19 0 1 := single (bind c_19_0_0.down (bind c_19_0_1.down (bind c_19_0_2.down (bind c_19_0_3.down c_19_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_1 : PLift (many 19 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_1 : Rows 19 1 2 := block c_19_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_23_0 : PLift (cut 19 23 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_23_1 : PLift (rest 19 23 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_23 : Rows 19 23 24 := single (bind c_19_23_0.down c_19_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_29 : PLift (many 19 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_29 : Rows 19 29 30 := block c_19_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_34 : PLift (many 19 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_34 : Rows 19 34 35 := block c_19_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_67 : PLift (many 19 67 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_67 : Rows 19 67 68 := block c_19_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_87 : PLift (many 19 87 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_87 : Rows 19 87 95 := block c_19_87.down

end KThree.SupportBatch3
