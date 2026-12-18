import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_9_0 : PLift (cut 0 9 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_9_1 : PLift (cut 0 9 19 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_9_2 : PLift (rest 0 9 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_9 : Rows 0 9 10 := single (bind c_0_9_0.down (bind c_0_9_1.down c_0_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_12 : PLift (many 0 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_12 : Rows 0 12 13 := block c_0_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_23 : PLift (many 0 23 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_23 : Rows 0 23 26 := block c_0_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_27_0 : PLift (cut 0 27 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_27_1 : PLift (cut 0 27 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_27_2 : PLift (rest 0 27 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_27 : Rows 0 27 28 := single (bind c_0_27_0.down (bind c_0_27_1.down c_0_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_28_0 : PLift (cut 0 28 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_28_1 : PLift (cut 0 28 4 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_28_2 : PLift (cut 0 28 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_28_3 : PLift (rest 0 28 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_28 : Rows 0 28 29 := single (bind c_0_28_0.down (bind c_0_28_1.down (bind c_0_28_2.down c_0_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_32 : PLift (many 0 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_32 : Rows 0 32 33 := block c_0_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_36 : PLift (many 0 36 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_36 : Rows 0 36 38 := block c_0_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_64 : PLift (many 0 64 64 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_64 : Rows 0 64 128 := block c_0_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_8_0 : PLift (cut 1 8 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_8_1 : PLift (cut 1 8 10 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_8_2 : PLift (rest 1 8 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_8 : Rows 1 8 9 := single (bind c_1_8_0.down (bind c_1_8_1.down c_1_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_9 : PLift (many 1 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_9 : Rows 1 9 10 := block c_1_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_16_0 : PLift (cut 1 16 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_16_1 : PLift (rest 1 16 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_16 : Rows 1 16 17 := single (bind c_1_16_0.down c_1_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_20 : PLift (many 1 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_20 : Rows 1 20 21 := block c_1_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_32_0 : PLift (cut 1 32 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_32_1 : PLift (rest 1 32 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_32 : Rows 1 32 33 := single (bind c_1_32_0.down c_1_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_39_0 : PLift (cut 1 39 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_39_1 : PLift (rest 1 39 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_39 : Rows 1 39 40 := single (bind c_1_39_0.down c_1_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_47_0 : PLift (cut 1 47 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_47_1 : PLift (rest 1 47 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_47 : Rows 1 47 48 := single (bind c_1_47_0.down c_1_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_59_0 : PLift (cut 1 59 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_59_1 : PLift (cut 1 59 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_59_2 : PLift (cut 1 59 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_59_3 : PLift (rest 1 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_59 : Rows 1 59 60 := single (bind c_1_59_0.down (bind c_1_59_1.down (bind c_1_59_2.down c_1_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_23_0 : PLift (cut 2 23 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_23_1 : PLift (rest 2 23 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_23 : Rows 2 23 24 := single (bind c_2_23_0.down c_2_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_41_0 : PLift (cut 2 41 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_41_1 : PLift (rest 2 41 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_41 : Rows 2 41 42 := single (bind c_2_41_0.down c_2_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_70 : PLift (many 2 70 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_70 : Rows 2 70 71 := block c_2_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_6_0 : PLift (cut 3 6 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_6_1 : PLift (rest 3 6 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_6 : Rows 3 6 7 := single (bind c_3_6_0.down c_3_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_13_0 : PLift (cut 3 13 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_13_1 : PLift (rest 3 13 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_13 : Rows 3 13 14 := single (bind c_3_13_0.down c_3_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_17_0 : PLift (cut 3 17 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_17_1 : PLift (cut 3 17 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_17_2 : PLift (cut 3 17 17 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_17_3 : PLift (rest 3 17 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_17 : Rows 3 17 18 := single (bind c_3_17_0.down (bind c_3_17_1.down (bind c_3_17_2.down c_3_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_34 : PLift (many 3 34 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_34 : Rows 3 34 36 := block c_3_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_96 : PLift (many 3 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_96 : Rows 3 96 98 := block c_3_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_5 : PLift (many 4 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_5 : Rows 4 5 6 := block c_4_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_10_0 : PLift (cut 4 10 0 40 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_10_1 : PLift (rest 4 10 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_10 : Rows 4 10 11 := single (bind c_4_10_0.down c_4_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_11_0 : PLift (cut 4 11 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_11_1 : PLift (rest 4 11 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_11 : Rows 4 11 12 := single (bind c_4_11_0.down c_4_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_16_0 : PLift (cut 4 16 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_16_1 : PLift (cut 4 16 16 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_16_2 : PLift (rest 4 16 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_16 : Rows 4 16 17 := single (bind c_4_16_0.down (bind c_4_16_1.down c_4_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_34 : PLift (many 4 34 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_34 : Rows 4 34 36 := block c_4_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_48_0 : PLift (cut 4 48 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_48_1 : PLift (rest 4 48 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_48 : Rows 4 48 49 := single (bind c_4_48_0.down c_4_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_62_0 : PLift (cut 4 62 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_62_1 : PLift (cut 4 62 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_62_2 : PLift (cut 4 62 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_62_3 : PLift (cut 4 62 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_62_4 : PLift (rest 4 62 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_62 : Rows 4 62 63 := single (bind c_4_62_0.down (bind c_4_62_1.down (bind c_4_62_2.down (bind c_4_62_3.down c_4_62_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_81 : PLift (many 4 81 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_81 : Rows 4 81 83 := block c_4_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_87_0 : PLift (cut 4 87 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_87_1 : PLift (cut 4 87 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_87_2 : PLift (rest 4 87 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_87 : Rows 4 87 88 := single (bind c_4_87_0.down (bind c_4_87_1.down c_4_87_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_47_0 : PLift (cut 5 47 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_47_1 : PLift (rest 5 47 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_47 : Rows 5 47 48 := single (bind c_5_47_0.down c_5_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_70 : PLift (many 5 70 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_70 : Rows 5 70 73 := block c_5_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_82_0 : PLift (cut 5 82 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_82_1 : PLift (rest 5 82 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_82 : Rows 5 82 83 := single (bind c_5_82_0.down c_5_82_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_85 : PLift (many 5 85 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_85 : Rows 5 85 87 := block c_5_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_34_0 : PLift (cut 6 34 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_34_1 : PLift (cut 6 34 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_34_2 : PLift (cut 6 34 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_34_3 : PLift (rest 6 34 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_34 : Rows 6 34 35 := single (bind c_6_34_0.down (bind c_6_34_1.down (bind c_6_34_2.down c_6_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_36 : PLift (many 6 36 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_36 : Rows 6 36 41 := block c_6_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_48 : PLift (many 6 48 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_48 : Rows 6 48 54 := block c_6_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_58 : PLift (many 6 58 10 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_58 : Rows 6 58 68 := block c_6_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_12_0 : PLift (cut 7 12 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_12_1 : PLift (rest 7 12 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_12 : Rows 7 12 13 := single (bind c_7_12_0.down c_7_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_17_0 : PLift (cut 7 17 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_17_1 : PLift (cut 7 17 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_17_2 : PLift (cut 7 17 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_17_3 : PLift (cut 7 17 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_17_4 : PLift (rest 7 17 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_17 : Rows 7 17 18 := single (bind c_7_17_0.down (bind c_7_17_1.down (bind c_7_17_2.down (bind c_7_17_3.down c_7_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_58 : PLift (many 7 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_58 : Rows 7 58 59 := block c_7_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_60 : PLift (many 7 60 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_60 : Rows 7 60 61 := block c_7_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_74 : PLift (many 7 74 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_74 : Rows 7 74 76 := block c_7_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_0_0 : PLift (cut 8 0 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_0_1 : PLift (cut 8 0 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_0_2 : PLift (cut 8 0 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_0_3 : PLift (cut 8 0 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_0_4 : PLift (cut 8 0 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_0_5 : PLift (rest 8 0 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_0 : Rows 8 0 1 := single (bind c_8_0_0.down (bind c_8_0_1.down (bind c_8_0_2.down (bind c_8_0_3.down (bind c_8_0_4.down c_8_0_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_3_0 : PLift (cut 8 3 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_3_1 : PLift (cut 8 3 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_3_2 : PLift (rest 8 3 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_3 : Rows 8 3 4 := single (bind c_8_3_0.down (bind c_8_3_1.down c_8_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_7 : PLift (many 8 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_7 : Rows 8 7 8 := block c_8_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_11 : PLift (many 8 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_11 : Rows 8 11 12 := block c_8_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_30_0 : PLift (cut 8 30 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_30_1 : PLift (cut 8 30 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_30_2 : PLift (cut 8 30 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_30_3 : PLift (cut 8 30 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_30_4 : PLift (cut 8 30 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_30_5 : PLift (cut 8 30 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_30_6 : PLift (rest 8 30 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_30 : Rows 8 30 31 := single (bind c_8_30_0.down (bind c_8_30_1.down (bind c_8_30_2.down (bind c_8_30_3.down (bind c_8_30_4.down (bind c_8_30_5.down c_8_30_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_41 : PLift (many 8 41 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_41 : Rows 8 41 43 := block c_8_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_45 : PLift (many 8 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_45 : Rows 8 45 46 := block c_8_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_50_0 : PLift (cut 8 50 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_50_1 : PLift (cut 8 50 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_50_2 : PLift (cut 8 50 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_50_3 : PLift (cut 8 50 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_50_4 : PLift (rest 8 50 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_50 : Rows 8 50 51 := single (bind c_8_50_0.down (bind c_8_50_1.down (bind c_8_50_2.down (bind c_8_50_3.down c_8_50_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_20_0 : PLift (cut 9 20 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_20_1 : PLift (cut 9 20 30 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_20_2 : PLift (rest 9 20 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_20 : Rows 9 20 21 := single (bind c_9_20_0.down (bind c_9_20_1.down c_9_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_29_0 : PLift (cut 9 29 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_29_1 : PLift (rest 9 29 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_29 : Rows 9 29 30 := single (bind c_9_29_0.down c_9_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_30_0 : PLift (cut 9 30 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_30_1 : PLift (cut 9 30 19 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_30_2 : PLift (rest 9 30 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_30 : Rows 9 30 31 := single (bind c_9_30_0.down (bind c_9_30_1.down c_9_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_70 : PLift (many 9 70 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_70 : Rows 9 70 72 := block c_9_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_80 : PLift (many 9 80 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_80 : Rows 9 80 83 := block c_9_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_10_0 : PLift (cut 10 10 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_10_1 : PLift (cut 10 10 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_10_2 : PLift (rest 10 10 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_10 : Rows 10 10 11 := single (bind c_10_10_0.down (bind c_10_10_1.down c_10_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_26_0 : PLift (cut 10 26 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_26_1 : PLift (cut 10 26 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_26_2 : PLift (cut 10 26 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_26_3 : PLift (cut 10 26 25 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_26_4 : PLift (rest 10 26 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_26 : Rows 10 26 27 := single (bind c_10_26_0.down (bind c_10_26_1.down (bind c_10_26_2.down (bind c_10_26_3.down c_10_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_43 : PLift (many 10 43 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_43 : Rows 10 43 45 := block c_10_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_58_0 : PLift (cut 10 58 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_58_1 : PLift (rest 10 58 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_58 : Rows 10 58 59 := single (bind c_10_58_0.down c_10_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_59_0 : PLift (cut 10 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_59_1 : PLift (cut 10 59 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_59_2 : PLift (cut 10 59 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_59_3 : PLift (rest 10 59 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_59 : Rows 10 59 60 := single (bind c_10_59_0.down (bind c_10_59_1.down (bind c_10_59_2.down c_10_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_69_0 : PLift (cut 10 69 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_69_1 : PLift (rest 10 69 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_69 : Rows 10 69 70 := single (bind c_10_69_0.down c_10_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_72 : PLift (many 10 72 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_72 : Rows 10 72 74 := block c_10_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_85 : PLift (many 10 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_85 : Rows 10 85 86 := block c_10_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_92 : PLift (many 10 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_92 : Rows 10 92 93 := block c_10_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_95_0 : PLift (cut 10 95 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_95_1 : PLift (rest 10 95 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_95 : Rows 10 95 96 := single (bind c_10_95_0.down c_10_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_2_0 : PLift (cut 11 2 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_2_1 : PLift (cut 11 2 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_2_2 : PLift (cut 11 2 13 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_2_3 : PLift (rest 11 2 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_2 : Rows 11 2 3 := single (bind c_11_2_0.down (bind c_11_2_1.down (bind c_11_2_2.down c_11_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_1_0 : PLift (cut 12 1 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_1_1 : PLift (rest 12 1 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_1 : Rows 12 1 2 := single (bind c_12_1_0.down c_12_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_18_0 : PLift (cut 12 18 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_18_1 : PLift (cut 12 18 13 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_18_2 : PLift (rest 12 18 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_18 : Rows 12 18 19 := single (bind c_12_18_0.down (bind c_12_18_1.down c_12_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_30_0 : PLift (cut 12 30 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_30_1 : PLift (rest 12 30 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_30 : Rows 12 30 31 := single (bind c_12_30_0.down c_12_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_44_0 : PLift (cut 12 44 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_44_1 : PLift (cut 12 44 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_44_2 : PLift (rest 12 44 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_44 : Rows 12 44 45 := single (bind c_12_44_0.down (bind c_12_44_1.down c_12_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_50_0 : PLift (cut 12 50 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_50_1 : PLift (rest 12 50 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_50 : Rows 12 50 51 := single (bind c_12_50_0.down c_12_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_72_0 : PLift (cut 12 72 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_72_1 : PLift (rest 12 72 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_72 : Rows 12 72 73 := single (bind c_12_72_0.down c_12_72_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_104 : PLift (many 12 104 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_104 : Rows 12 104 140 := block c_12_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_0 : PLift (cut 13 12 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_1 : PLift (cut 13 12 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_2 : PLift (cut 13 12 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_3 : PLift (cut 13 12 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_4 : PLift (cut 13 12 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_5 : PLift (cut 13 12 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_6 : PLift (cut 13 12 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_7 : PLift (cut 13 12 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_8 : PLift (cut 13 12 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_9 : PLift (cut 13 12 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_10 : PLift (cut 13 12 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_12_11 : PLift (rest 13 12 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_12 : Rows 13 12 13 := single (bind c_13_12_0.down (bind c_13_12_1.down (bind c_13_12_2.down (bind c_13_12_3.down (bind c_13_12_4.down (bind c_13_12_5.down (bind c_13_12_6.down (bind c_13_12_7.down (bind c_13_12_8.down (bind c_13_12_9.down (bind c_13_12_10.down c_13_12_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_33_0 : PLift (cut 13 33 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_33_1 : PLift (rest 13 33 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_33 : Rows 13 33 34 := single (bind c_13_33_0.down c_13_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_65_0 : PLift (cut 13 65 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_65_1 : PLift (cut 13 65 1 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_65_2 : PLift (cut 13 65 3 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_65_3 : PLift (cut 13 65 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_65_4 : PLift (rest 13 65 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_65 : Rows 13 65 66 := single (bind c_13_65_0.down (bind c_13_65_1.down (bind c_13_65_2.down (bind c_13_65_3.down c_13_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_67 : PLift (many 13 67 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_67 : Rows 13 67 68 := block c_13_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_93 : PLift (many 13 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_93 : Rows 13 93 94 := block c_13_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_27_0 : PLift (cut 14 27 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_27_1 : PLift (cut 14 27 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_27_2 : PLift (cut 14 27 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_27_3 : PLift (rest 14 27 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_27 : Rows 14 27 28 := single (bind c_14_27_0.down (bind c_14_27_1.down (bind c_14_27_2.down c_14_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_34_0 : PLift (cut 14 34 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_34_1 : PLift (rest 14 34 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_34 : Rows 14 34 35 := single (bind c_14_34_0.down c_14_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_53_0 : PLift (cut 14 53 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_53_1 : PLift (cut 14 53 2 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_53_2 : PLift (rest 14 53 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_53 : Rows 14 53 54 := single (bind c_14_53_0.down (bind c_14_53_1.down c_14_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_66 : PLift (many 14 66 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_66 : Rows 14 66 69 := block c_14_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_11_0 : PLift (cut 15 11 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_11_1 : PLift (cut 15 11 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_11_2 : PLift (rest 15 11 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_11 : Rows 15 11 12 := single (bind c_15_11_0.down (bind c_15_11_1.down c_15_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_12_0 : PLift (cut 15 12 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_12_1 : PLift (cut 15 12 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_12_2 : PLift (cut 15 12 11 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_12_3 : PLift (rest 15 12 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_12 : Rows 15 12 13 := single (bind c_15_12_0.down (bind c_15_12_1.down (bind c_15_12_2.down c_15_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_14 : PLift (many 15 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_14 : Rows 15 14 15 := block c_15_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_21_0 : PLift (cut 15 21 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_21_1 : PLift (cut 15 21 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_21_2 : PLift (cut 15 21 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_21_3 : PLift (cut 15 21 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_21_4 : PLift (cut 15 21 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_21_5 : PLift (rest 15 21 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_21 : Rows 15 21 22 := single (bind c_15_21_0.down (bind c_15_21_1.down (bind c_15_21_2.down (bind c_15_21_3.down (bind c_15_21_4.down c_15_21_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_42_0 : PLift (cut 15 42 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_42_1 : PLift (cut 15 42 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_42_2 : PLift (cut 15 42 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_42_3 : PLift (cut 15 42 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_42_4 : PLift (rest 15 42 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_42 : Rows 15 42 43 := single (bind c_15_42_0.down (bind c_15_42_1.down (bind c_15_42_2.down (bind c_15_42_3.down c_15_42_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_12 : PLift (many 16 12 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_12 : Rows 16 12 14 := block c_16_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_30 : PLift (many 16 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_30 : Rows 16 30 31 := block c_16_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_45_0 : PLift (cut 16 45 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_45_1 : PLift (rest 16 45 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_45 : Rows 16 45 46 := single (bind c_16_45_0.down c_16_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_47_0 : PLift (cut 16 47 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_47_1 : PLift (cut 16 47 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_47_2 : PLift (rest 16 47 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_47 : Rows 16 47 48 := single (bind c_16_47_0.down (bind c_16_47_1.down c_16_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_49_0 : PLift (cut 16 49 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_49_1 : PLift (cut 16 49 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_49_2 : PLift (rest 16 49 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_49 : Rows 16 49 50 := single (bind c_16_49_0.down (bind c_16_49_1.down c_16_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_69_0 : PLift (cut 16 69 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_69_1 : PLift (cut 16 69 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_69_2 : PLift (cut 16 69 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_69_3 : PLift (cut 16 69 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_69_4 : PLift (cut 16 69 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_69_5 : PLift (cut 16 69 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_69_6 : PLift (rest 16 69 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_69 : Rows 16 69 70 := single (bind c_16_69_0.down (bind c_16_69_1.down (bind c_16_69_2.down (bind c_16_69_3.down (bind c_16_69_4.down (bind c_16_69_5.down c_16_69_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_96 : PLift (many 16 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_96 : Rows 16 96 97 := block c_16_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_37_0 : PLift (cut 17 37 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_37_1 : PLift (cut 17 37 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_37_2 : PLift (rest 17 37 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_37 : Rows 17 37 38 := single (bind c_17_37_0.down (bind c_17_37_1.down c_17_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_47_0 : PLift (cut 17 47 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_47_1 : PLift (cut 17 47 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_47_2 : PLift (cut 17 47 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_47_3 : PLift (rest 17 47 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_47 : Rows 17 47 48 := single (bind c_17_47_0.down (bind c_17_47_1.down (bind c_17_47_2.down c_17_47_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_52_0 : PLift (cut 17 52 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_52_1 : PLift (cut 17 52 3 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_52_2 : PLift (cut 17 52 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_52_3 : PLift (cut 17 52 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_52_4 : PLift (rest 17 52 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_52 : Rows 17 52 53 := single (bind c_17_52_0.down (bind c_17_52_1.down (bind c_17_52_2.down (bind c_17_52_3.down c_17_52_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_72 : PLift (many 17 72 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_72 : Rows 17 72 74 := block c_17_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_74_0 : PLift (cut 17 74 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_74_1 : PLift (cut 17 74 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_74_2 : PLift (rest 17 74 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_74 : Rows 17 74 75 := single (bind c_17_74_0.down (bind c_17_74_1.down c_17_74_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_90 : PLift (many 17 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_90 : Rows 17 90 91 := block c_17_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_107_0 : PLift (cut 17 107 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_107_1 : PLift (rest 17 107 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_107 : Rows 17 107 108 := single (bind c_17_107_0.down c_17_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_24_0 : PLift (cut 18 24 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_24_1 : PLift (rest 18 24 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_24 : Rows 18 24 25 := single (bind c_18_24_0.down c_18_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_25_0 : PLift (cut 18 25 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_25_1 : PLift (cut 18 25 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_25_2 : PLift (rest 18 25 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_25 : Rows 18 25 26 := single (bind c_18_25_0.down (bind c_18_25_1.down c_18_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_101 : PLift (many 18 101 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_101 : Rows 18 101 140 := block c_18_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_0 : PLift (cut 19 5 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_1 : PLift (cut 19 5 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_2 : PLift (cut 19 5 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_3 : PLift (cut 19 5 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_4 : PLift (cut 19 5 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_5 : PLift (cut 19 5 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_6 : PLift (cut 19 5 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_7 : PLift (cut 19 5 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_5_8 : PLift (rest 19 5 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_5 : Rows 19 5 6 := single (bind c_19_5_0.down (bind c_19_5_1.down (bind c_19_5_2.down (bind c_19_5_3.down (bind c_19_5_4.down (bind c_19_5_5.down (bind c_19_5_6.down (bind c_19_5_7.down c_19_5_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_0 : PLift (cut 19 10 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_1 : PLift (cut 19 10 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_2 : PLift (cut 19 10 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_3 : PLift (cut 19 10 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_4 : PLift (cut 19 10 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_5 : PLift (cut 19 10 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_6 : PLift (cut 19 10 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_10_7 : PLift (rest 19 10 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_10 : Rows 19 10 11 := single (bind c_19_10_0.down (bind c_19_10_1.down (bind c_19_10_2.down (bind c_19_10_3.down (bind c_19_10_4.down (bind c_19_10_5.down (bind c_19_10_6.down c_19_10_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_12_0 : PLift (cut 19 12 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_12_1 : PLift (cut 19 12 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_12_2 : PLift (cut 19 12 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_12_3 : PLift (cut 19 12 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_12_4 : PLift (cut 19 12 34 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_12_5 : PLift (cut 19 12 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_12_6 : PLift (rest 19 12 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_12 : Rows 19 12 13 := single (bind c_19_12_0.down (bind c_19_12_1.down (bind c_19_12_2.down (bind c_19_12_3.down (bind c_19_12_4.down (bind c_19_12_5.down c_19_12_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_0 : PLift (cut 19 22 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_1 : PLift (cut 19 22 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_2 : PLift (cut 19 22 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_3 : PLift (cut 19 22 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_4 : PLift (cut 19 22 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_5 : PLift (cut 19 22 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_6 : PLift (cut 19 22 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_7 : PLift (cut 19 22 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_22_8 : PLift (rest 19 22 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_22 : Rows 19 22 23 := single (bind c_19_22_0.down (bind c_19_22_1.down (bind c_19_22_2.down (bind c_19_22_3.down (bind c_19_22_4.down (bind c_19_22_5.down (bind c_19_22_6.down (bind c_19_22_7.down c_19_22_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_27_0 : PLift (cut 19 27 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_27_1 : PLift (rest 19 27 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_27 : Rows 19 27 28 := single (bind c_19_27_0.down c_19_27_1.down)

end KThree.SupportBatch3
