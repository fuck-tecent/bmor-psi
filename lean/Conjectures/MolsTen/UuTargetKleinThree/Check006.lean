import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_0_0 : PLift (cut 0 0 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_0_1 : PLift (rest 0 0 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_0 : Rows 0 0 1 := single (bind c_0_0_0.down c_0_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_18_0 : PLift (cut 0 18 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_18_1 : PLift (cut 0 18 4 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_18_2 : PLift (cut 0 18 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_18_3 : PLift (cut 0 18 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_18_4 : PLift (rest 0 18 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_18 : Rows 0 18 19 := single (bind c_0_18_0.down (bind c_0_18_1.down (bind c_0_18_2.down (bind c_0_18_3.down c_0_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_20_0 : PLift (cut 0 20 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_20_1 : PLift (cut 0 20 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_20_2 : PLift (rest 0 20 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_20 : Rows 0 20 21 := single (bind c_0_20_0.down (bind c_0_20_1.down c_0_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_28_0 : PLift (cut 1 28 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_28_1 : PLift (rest 1 28 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_28 : Rows 1 28 29 := single (bind c_1_28_0.down c_1_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_62_0 : PLift (cut 1 62 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_62_1 : PLift (rest 1 62 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_62 : Rows 1 62 63 := single (bind c_1_62_0.down c_1_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_65 : PLift (many 1 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_65 : Rows 1 65 66 := block c_1_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_66 : PLift (many 1 66 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_66 : Rows 1 66 68 := block c_1_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_22 : PLift (many 2 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_22 : Rows 2 22 23 := block c_2_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_36 : PLift (many 2 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_36 : Rows 2 36 37 := block c_2_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_71_0 : PLift (cut 2 71 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_71_1 : PLift (rest 2 71 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_71 : Rows 2 71 72 := single (bind c_2_71_0.down c_2_71_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_72 : PLift (many 2 72 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_72 : Rows 2 72 77 := block c_2_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_94 : PLift (many 2 94 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_94 : Rows 2 94 96 := block c_2_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_7_0 : PLift (cut 3 7 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_7_1 : PLift (rest 3 7 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_7 : Rows 3 7 8 := single (bind c_3_7_0.down c_3_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_30 : PLift (many 3 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_30 : Rows 3 30 31 := block c_3_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_48_0 : PLift (cut 3 48 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_48_1 : PLift (rest 3 48 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_48 : Rows 3 48 49 := single (bind c_3_48_0.down c_3_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_66 : PLift (many 3 66 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_66 : Rows 3 66 69 := block c_3_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_4_0 : PLift (cut 4 4 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_4_1 : PLift (cut 4 4 6 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_4_2 : PLift (cut 4 4 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_4_3 : PLift (rest 4 4 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_4 : Rows 4 4 5 := single (bind c_4_4_0.down (bind c_4_4_1.down (bind c_4_4_2.down c_4_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_7_0 : PLift (cut 4 7 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_7_1 : PLift (rest 4 7 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_7 : Rows 4 7 8 := single (bind c_4_7_0.down c_4_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_13_0 : PLift (cut 4 13 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_13_1 : PLift (cut 4 13 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_13_2 : PLift (rest 4 13 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_13 : Rows 4 13 14 := single (bind c_4_13_0.down (bind c_4_13_1.down c_4_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_23_0 : PLift (cut 4 23 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_23_1 : PLift (cut 4 23 7 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_23_2 : PLift (rest 4 23 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_23 : Rows 4 23 24 := single (bind c_4_23_0.down (bind c_4_23_1.down c_4_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_29 : PLift (many 4 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_29 : Rows 4 29 30 := block c_4_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_38_0 : PLift (cut 4 38 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_38_1 : PLift (rest 4 38 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_38 : Rows 4 38 39 := single (bind c_4_38_0.down c_4_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_71 : PLift (many 4 71 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_71 : Rows 4 71 74 := block c_4_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_99 : PLift (many 4 99 33 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_99 : Rows 4 99 132 := block c_4_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_12_0 : PLift (cut 5 12 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_12_1 : PLift (cut 5 12 13 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_12_2 : PLift (rest 5 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_12 : Rows 5 12 13 := single (bind c_5_12_0.down (bind c_5_12_1.down c_5_12_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_16_0 : PLift (cut 5 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_16_1 : PLift (cut 5 16 12 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_16_2 : PLift (rest 5 16 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_16 : Rows 5 16 17 := single (bind c_5_16_0.down (bind c_5_16_1.down c_5_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_35_0 : PLift (cut 5 35 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_35_1 : PLift (rest 5 35 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_35 : Rows 5 35 36 := single (bind c_5_35_0.down c_5_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_41_0 : PLift (cut 5 41 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_41_1 : PLift (rest 5 41 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_41 : Rows 5 41 42 := single (bind c_5_41_0.down c_5_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_43_0 : PLift (cut 5 43 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_43_1 : PLift (rest 5 43 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_43 : Rows 5 43 44 := single (bind c_5_43_0.down c_5_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_49_0 : PLift (cut 5 49 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_49_1 : PLift (cut 5 49 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_49_2 : PLift (rest 5 49 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_49 : Rows 5 49 50 := single (bind c_5_49_0.down (bind c_5_49_1.down c_5_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_78 : PLift (many 5 78 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_78 : Rows 5 78 79 := block c_5_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_87_0 : PLift (cut 5 87 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_87_1 : PLift (rest 5 87 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_87 : Rows 5 87 88 := single (bind c_5_87_0.down c_5_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_0_0 : PLift (cut 6 0 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_0_1 : PLift (cut 6 0 19 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_0_2 : PLift (rest 6 0 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_0 : Rows 6 0 1 := single (bind c_6_0_0.down (bind c_6_0_1.down c_6_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_13_0 : PLift (cut 6 13 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_13_1 : PLift (rest 6 13 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_13 : Rows 6 13 14 := single (bind c_6_13_0.down c_6_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_33 : PLift (many 6 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_33 : Rows 6 33 34 := block c_6_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_1_0 : PLift (cut 7 1 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_1_1 : PLift (cut 7 1 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_1_2 : PLift (cut 7 1 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_1_3 : PLift (cut 7 1 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_1_4 : PLift (cut 7 1 25 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_1_5 : PLift (cut 7 1 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_1_6 : PLift (rest 7 1 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_1 : Rows 7 1 2 := single (bind c_7_1_0.down (bind c_7_1_1.down (bind c_7_1_2.down (bind c_7_1_3.down (bind c_7_1_4.down (bind c_7_1_5.down c_7_1_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_6_0 : PLift (cut 7 6 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_6_1 : PLift (rest 7 6 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_6 : Rows 7 6 7 := single (bind c_7_6_0.down c_7_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_9_0 : PLift (cut 7 9 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_9_1 : PLift (cut 7 9 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_9_2 : PLift (cut 7 9 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_9_3 : PLift (cut 7 9 24 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_9_4 : PLift (rest 7 9 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_9 : Rows 7 9 10 := single (bind c_7_9_0.down (bind c_7_9_1.down (bind c_7_9_2.down (bind c_7_9_3.down c_7_9_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_0 : PLift (cut 7 13 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_1 : PLift (cut 7 13 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_2 : PLift (cut 7 13 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_3 : PLift (cut 7 13 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_4 : PLift (cut 7 13 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_5 : PLift (cut 7 13 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_6 : PLift (cut 7 13 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_13_7 : PLift (rest 7 13 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_13 : Rows 7 13 14 := single (bind c_7_13_0.down (bind c_7_13_1.down (bind c_7_13_2.down (bind c_7_13_3.down (bind c_7_13_4.down (bind c_7_13_5.down (bind c_7_13_6.down c_7_13_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_54_0 : PLift (cut 7 54 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_54_1 : PLift (cut 7 54 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_54_2 : PLift (cut 7 54 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_54_3 : PLift (cut 7 54 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_54_4 : PLift (cut 7 54 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_54_5 : PLift (cut 7 54 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_54_6 : PLift (rest 7 54 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_54 : Rows 7 54 55 := single (bind c_7_54_0.down (bind c_7_54_1.down (bind c_7_54_2.down (bind c_7_54_3.down (bind c_7_54_4.down (bind c_7_54_5.down c_7_54_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_65_0 : PLift (cut 7 65 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_65_1 : PLift (cut 7 65 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_65_2 : PLift (cut 7 65 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_65_3 : PLift (cut 7 65 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_65_4 : PLift (rest 7 65 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_65 : Rows 7 65 66 := single (bind c_7_65_0.down (bind c_7_65_1.down (bind c_7_65_2.down (bind c_7_65_3.down c_7_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_76_0 : PLift (cut 7 76 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_76_1 : PLift (cut 7 76 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_76_2 : PLift (rest 7 76 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_76 : Rows 7 76 77 := single (bind c_7_76_0.down (bind c_7_76_1.down c_7_76_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_97 : PLift (many 7 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_97 : Rows 7 97 98 := block c_7_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_10_0 : PLift (cut 8 10 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_10_1 : PLift (cut 8 10 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_10_2 : PLift (cut 8 10 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_10_3 : PLift (cut 8 10 24 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_10_4 : PLift (rest 8 10 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_10 : Rows 8 10 11 := single (bind c_8_10_0.down (bind c_8_10_1.down (bind c_8_10_2.down (bind c_8_10_3.down c_8_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_14 : PLift (many 8 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_14 : Rows 8 14 15 := block c_8_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_16_0 : PLift (cut 8 16 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_16_1 : PLift (cut 8 16 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_16_2 : PLift (cut 8 16 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_16_3 : PLift (cut 8 16 29 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_16_4 : PLift (cut 8 16 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_16_5 : PLift (rest 8 16 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_16 : Rows 8 16 17 := single (bind c_8_16_0.down (bind c_8_16_1.down (bind c_8_16_2.down (bind c_8_16_3.down (bind c_8_16_4.down c_8_16_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_23_0 : PLift (cut 8 23 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_23_1 : PLift (cut 8 23 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_23_2 : PLift (cut 8 23 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_23_3 : PLift (cut 8 23 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_23_4 : PLift (rest 8 23 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_23 : Rows 8 23 24 := single (bind c_8_23_0.down (bind c_8_23_1.down (bind c_8_23_2.down (bind c_8_23_3.down c_8_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_31 : PLift (many 8 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_31 : Rows 8 31 32 := block c_8_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_44_0 : PLift (cut 8 44 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_44_1 : PLift (cut 8 44 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_44_2 : PLift (cut 8 44 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_44_3 : PLift (cut 8 44 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_44_4 : PLift (rest 8 44 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_44 : Rows 8 44 45 := single (bind c_8_44_0.down (bind c_8_44_1.down (bind c_8_44_2.down (bind c_8_44_3.down c_8_44_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_52 : PLift (many 8 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_52 : Rows 8 52 53 := block c_8_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_78 : PLift (many 8 78 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_78 : Rows 8 78 82 := block c_8_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_24_0 : PLift (cut 9 24 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_24_1 : PLift (rest 9 24 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_24 : Rows 9 24 25 := single (bind c_9_24_0.down c_9_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_27_0 : PLift (cut 9 27 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_27_1 : PLift (cut 9 27 26 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_27_2 : PLift (rest 9 27 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_27 : Rows 9 27 28 := single (bind c_9_27_0.down (bind c_9_27_1.down c_9_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_28_0 : PLift (cut 9 28 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_28_1 : PLift (cut 9 28 20 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_28_2 : PLift (rest 9 28 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_28 : Rows 9 28 29 := single (bind c_9_28_0.down (bind c_9_28_1.down c_9_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_39_0 : PLift (cut 9 39 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_39_1 : PLift (rest 9 39 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_39 : Rows 9 39 40 := single (bind c_9_39_0.down c_9_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_43_0 : PLift (cut 9 43 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_43_1 : PLift (rest 9 43 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_43 : Rows 9 43 44 := single (bind c_9_43_0.down c_9_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_46_0 : PLift (cut 9 46 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_46_1 : PLift (rest 9 46 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_46 : Rows 9 46 47 := single (bind c_9_46_0.down c_9_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_53 : PLift (many 9 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_53 : Rows 9 53 54 := block c_9_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_57 : PLift (many 9 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_57 : Rows 9 57 58 := block c_9_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_60 : PLift (many 9 60 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_60 : Rows 9 60 62 := block c_9_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_0_0 : PLift (cut 10 0 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_0_1 : PLift (cut 10 0 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_0_2 : PLift (cut 10 0 19 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_0_3 : PLift (cut 10 0 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_0_4 : PLift (cut 10 0 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_0_5 : PLift (rest 10 0 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_0 : Rows 10 0 1 := single (bind c_10_0_0.down (bind c_10_0_1.down (bind c_10_0_2.down (bind c_10_0_3.down (bind c_10_0_4.down c_10_0_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_6 : PLift (many 10 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_6 : Rows 10 6 7 := block c_10_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_13 : PLift (many 10 13 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_13 : Rows 10 13 15 := block c_10_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_17_0 : PLift (cut 10 17 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_17_1 : PLift (rest 10 17 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_17 : Rows 10 17 18 := single (bind c_10_17_0.down c_10_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_34_0 : PLift (cut 10 34 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_34_1 : PLift (cut 10 34 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_34_2 : PLift (cut 10 34 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_34_3 : PLift (cut 10 34 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_34_4 : PLift (cut 10 34 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_34_5 : PLift (cut 10 34 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_34_6 : PLift (rest 10 34 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_34 : Rows 10 34 35 := single (bind c_10_34_0.down (bind c_10_34_1.down (bind c_10_34_2.down (bind c_10_34_3.down (bind c_10_34_4.down (bind c_10_34_5.down c_10_34_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_61_0 : PLift (cut 10 61 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_61_1 : PLift (cut 10 61 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_61_2 : PLift (rest 10 61 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_61 : Rows 10 61 62 := single (bind c_10_61_0.down (bind c_10_61_1.down c_10_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_62_0 : PLift (cut 10 62 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_62_1 : PLift (cut 10 62 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_62_2 : PLift (rest 10 62 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_62 : Rows 10 62 63 := single (bind c_10_62_0.down (bind c_10_62_1.down c_10_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_90 : PLift (many 10 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_90 : Rows 10 90 92 := block c_10_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_94 : PLift (many 10 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_94 : Rows 10 94 95 := block c_10_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_19 : PLift (many 11 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_19 : Rows 11 19 20 := block c_11_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_41_0 : PLift (cut 11 41 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_41_1 : PLift (rest 11 41 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_41 : Rows 11 41 42 := single (bind c_11_41_0.down c_11_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_55_0 : PLift (cut 11 55 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_55_1 : PLift (rest 11 55 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_55 : Rows 11 55 56 := single (bind c_11_55_0.down c_11_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_27_0 : PLift (cut 12 27 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_27_1 : PLift (cut 12 27 25 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_27_2 : PLift (rest 12 27 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_27 : Rows 12 27 28 := single (bind c_12_27_0.down (bind c_12_27_1.down c_12_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_28_0 : PLift (cut 12 28 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_28_1 : PLift (cut 12 28 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_28_2 : PLift (rest 12 28 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_28 : Rows 12 28 29 := single (bind c_12_28_0.down (bind c_12_28_1.down c_12_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_35_0 : PLift (cut 12 35 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_35_1 : PLift (cut 12 35 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_35_2 : PLift (rest 12 35 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_35 : Rows 12 35 36 := single (bind c_12_35_0.down (bind c_12_35_1.down c_12_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_39_0 : PLift (cut 12 39 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_39_1 : PLift (rest 12 39 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_39 : Rows 12 39 40 := single (bind c_12_39_0.down c_12_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_52 : PLift (many 12 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_52 : Rows 12 52 53 := block c_12_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_59_0 : PLift (cut 12 59 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_59_1 : PLift (cut 12 59 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_59_2 : PLift (rest 12 59 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_59 : Rows 12 59 60 := single (bind c_12_59_0.down (bind c_12_59_1.down c_12_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_60_0 : PLift (cut 12 60 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_60_1 : PLift (rest 12 60 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_60 : Rows 12 60 61 := single (bind c_12_60_0.down c_12_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_4_0 : PLift (cut 13 4 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_4_1 : PLift (cut 13 4 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_4_2 : PLift (cut 13 4 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_4_3 : PLift (rest 13 4 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_4 : Rows 13 4 5 := single (bind c_13_4_0.down (bind c_13_4_1.down (bind c_13_4_2.down c_13_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_0 : PLift (cut 13 19 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_1 : PLift (cut 13 19 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_2 : PLift (cut 13 19 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_3 : PLift (cut 13 19 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_4 : PLift (cut 13 19 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_5 : PLift (cut 13 19 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_6 : PLift (cut 13 19 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_7 : PLift (cut 13 19 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_8 : PLift (cut 13 19 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_19_9 : PLift (rest 13 19 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_19 : Rows 13 19 20 := single (bind c_13_19_0.down (bind c_13_19_1.down (bind c_13_19_2.down (bind c_13_19_3.down (bind c_13_19_4.down (bind c_13_19_5.down (bind c_13_19_6.down (bind c_13_19_7.down (bind c_13_19_8.down c_13_19_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_25_0 : PLift (cut 13 25 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_25_1 : PLift (cut 13 25 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_25_2 : PLift (cut 13 25 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_25_3 : PLift (cut 13 25 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_25_4 : PLift (cut 13 25 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_25_5 : PLift (cut 13 25 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_25_6 : PLift (rest 13 25 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_25 : Rows 13 25 26 := single (bind c_13_25_0.down (bind c_13_25_1.down (bind c_13_25_2.down (bind c_13_25_3.down (bind c_13_25_4.down (bind c_13_25_5.down c_13_25_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_26_0 : PLift (cut 13 26 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_26_1 : PLift (cut 13 26 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_26_2 : PLift (cut 13 26 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_26_3 : PLift (cut 13 26 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_26_4 : PLift (cut 13 26 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_26_5 : PLift (rest 13 26 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_26 : Rows 13 26 27 := single (bind c_13_26_0.down (bind c_13_26_1.down (bind c_13_26_2.down (bind c_13_26_3.down (bind c_13_26_4.down c_13_26_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_35 : PLift (many 13 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_35 : Rows 13 35 36 := block c_13_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_40 : PLift (many 13 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_40 : Rows 13 40 41 := block c_13_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_69 : PLift (many 13 69 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_69 : Rows 13 69 71 := block c_13_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_79 : PLift (many 13 79 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_79 : Rows 13 79 80 := block c_13_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_90_0 : PLift (cut 13 90 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_90_1 : PLift (rest 13 90 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_90 : Rows 13 90 91 := single (bind c_13_90_0.down c_13_90_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_102 : PLift (many 13 102 34 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_102 : Rows 13 102 136 := block c_13_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_6_0 : PLift (cut 14 6 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_6_1 : PLift (rest 14 6 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_6 : Rows 14 6 7 := single (bind c_14_6_0.down c_14_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_78 : PLift (many 14 78 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_78 : Rows 14 78 84 := block c_14_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_0 : PLift (cut 15 2 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_1 : PLift (cut 15 2 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_2 : PLift (cut 15 2 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_3 : PLift (cut 15 2 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_4 : PLift (cut 15 2 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_5 : PLift (cut 15 2 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_6 : PLift (cut 15 2 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_7 : PLift (cut 15 2 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_8 : PLift (cut 15 2 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_9 : PLift (cut 15 2 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_10 : PLift (cut 15 2 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_2_11 : PLift (rest 15 2 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_2 : Rows 15 2 3 := single (bind c_15_2_0.down (bind c_15_2_1.down (bind c_15_2_2.down (bind c_15_2_3.down (bind c_15_2_4.down (bind c_15_2_5.down (bind c_15_2_6.down (bind c_15_2_7.down (bind c_15_2_8.down (bind c_15_2_9.down (bind c_15_2_10.down c_15_2_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_20 : PLift (many 15 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_20 : Rows 15 20 21 := block c_15_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_35_0 : PLift (cut 15 35 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_35_1 : PLift (rest 15 35 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_35 : Rows 15 35 36 := single (bind c_15_35_0.down c_15_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_58 : PLift (many 15 58 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_58 : Rows 15 58 63 := block c_15_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_6_0 : PLift (cut 16 6 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_6_1 : PLift (rest 16 6 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_6 : Rows 16 6 7 := single (bind c_16_6_0.down c_16_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_17_0 : PLift (cut 16 17 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_17_1 : PLift (cut 16 17 1 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_17_2 : PLift (cut 16 17 5 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_17_3 : PLift (cut 16 17 30 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_17_4 : PLift (rest 16 17 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_17 : Rows 16 17 18 := single (bind c_16_17_0.down (bind c_16_17_1.down (bind c_16_17_2.down (bind c_16_17_3.down c_16_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_57_0 : PLift (cut 16 57 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_57_1 : PLift (cut 16 57 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_57_2 : PLift (cut 16 57 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_57_3 : PLift (rest 16 57 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_57 : Rows 16 57 58 := single (bind c_16_57_0.down (bind c_16_57_1.down (bind c_16_57_2.down c_16_57_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_83 : PLift (many 16 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_83 : Rows 16 83 84 := block c_16_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_88 : PLift (many 16 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_88 : Rows 16 88 89 := block c_16_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_94 : PLift (many 16 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_94 : Rows 16 94 95 := block c_16_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_11_0 : PLift (cut 17 11 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_11_1 : PLift (rest 17 11 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_11 : Rows 17 11 12 := single (bind c_17_11_0.down c_17_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_23 : PLift (many 17 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_23 : Rows 17 23 24 := block c_17_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_29 : PLift (many 17 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_29 : Rows 17 29 30 := block c_17_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_30_0 : PLift (cut 17 30 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_30_1 : PLift (cut 17 30 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_30_2 : PLift (cut 17 30 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_30_3 : PLift (cut 17 30 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_30_4 : PLift (rest 17 30 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_30 : Rows 17 30 31 := single (bind c_17_30_0.down (bind c_17_30_1.down (bind c_17_30_2.down (bind c_17_30_3.down c_17_30_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_34_0 : PLift (cut 17 34 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_34_1 : PLift (rest 17 34 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_34 : Rows 17 34 35 := single (bind c_17_34_0.down c_17_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_55_0 : PLift (cut 17 55 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_55_1 : PLift (cut 17 55 5 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_55_2 : PLift (rest 17 55 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_55 : Rows 17 55 56 := single (bind c_17_55_0.down (bind c_17_55_1.down c_17_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_57_0 : PLift (cut 17 57 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_57_1 : PLift (cut 17 57 4 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_57_2 : PLift (rest 17 57 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_57 : Rows 17 57 58 := single (bind c_17_57_0.down (bind c_17_57_1.down c_17_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_75 : PLift (many 17 75 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_75 : Rows 17 75 79 := block c_17_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_79 : PLift (many 17 79 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_79 : Rows 17 79 80 := block c_17_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_15 : PLift (many 18 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_15 : Rows 18 15 16 := block c_18_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_4_0 : PLift (cut 19 4 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_4_1 : PLift (cut 19 4 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_4_2 : PLift (cut 19 4 20 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_4_3 : PLift (rest 19 4 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_4 : Rows 19 4 5 := single (bind c_19_4_0.down (bind c_19_4_1.down (bind c_19_4_2.down c_19_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_6_0 : PLift (cut 19 6 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_6_1 : PLift (rest 19 6 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_6 : Rows 19 6 7 := single (bind c_19_6_0.down c_19_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_39_0 : PLift (cut 19 39 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_39_1 : PLift (cut 19 39 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_39_2 : PLift (cut 19 39 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_39_3 : PLift (rest 19 39 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_39 : Rows 19 39 40 := single (bind c_19_39_0.down (bind c_19_39_1.down (bind c_19_39_2.down c_19_39_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_65 : PLift (many 19 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_65 : Rows 19 65 66 := block c_19_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_69 : PLift (many 19 69 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_69 : Rows 19 69 73 := block c_19_69.down

end KThree.SupportBatch3
