import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_3_0 : PLift (cut 0 3 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_3_1 : PLift (cut 0 3 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_3_2 : PLift (cut 0 3 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_3_3 : PLift (rest 0 3 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_3 : Rows 0 3 4 := single (bind c_0_3_0.down (bind c_0_3_1.down (bind c_0_3_2.down c_0_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_16_0 : PLift (cut 0 16 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_16_1 : PLift (rest 0 16 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_16 : Rows 0 16 17 := single (bind c_0_16_0.down c_0_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_21 : PLift (many 0 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_21 : Rows 0 21 22 := block c_0_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_29_0 : PLift (cut 0 29 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_29_1 : PLift (cut 0 29 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_29_2 : PLift (rest 0 29 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_29 : Rows 0 29 30 := single (bind c_0_29_0.down (bind c_0_29_1.down c_0_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_46 : PLift (many 0 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_46 : Rows 0 46 47 := block c_0_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_51_0 : PLift (cut 0 51 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_51_1 : PLift (rest 0 51 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_51 : Rows 0 51 52 := single (bind c_0_51_0.down c_0_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_63_0 : PLift (cut 0 63 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_63_1 : PLift (rest 0 63 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_63 : Rows 0 63 64 := single (bind c_0_63_0.down c_0_63_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_27_0 : PLift (cut 1 27 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_27_1 : PLift (cut 1 27 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_27_2 : PLift (rest 1 27 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_27 : Rows 1 27 28 := single (bind c_1_27_0.down (bind c_1_27_1.down c_1_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_33_0 : PLift (cut 1 33 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_33_1 : PLift (cut 1 33 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_33_2 : PLift (cut 1 33 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_33_3 : PLift (cut 1 33 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_33_4 : PLift (cut 1 33 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_33_5 : PLift (cut 1 33 33 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_33_6 : PLift (rest 1 33 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_33 : Rows 1 33 34 := single (bind c_1_33_0.down (bind c_1_33_1.down (bind c_1_33_2.down (bind c_1_33_3.down (bind c_1_33_4.down (bind c_1_33_5.down c_1_33_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_52 : PLift (many 1 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_52 : Rows 1 52 53 := block c_1_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_56 : PLift (many 1 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_56 : Rows 1 56 57 := block c_1_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_57_0 : PLift (cut 1 57 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_57_1 : PLift (cut 1 57 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_57_2 : PLift (rest 1 57 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_57 : Rows 1 57 58 := single (bind c_1_57_0.down (bind c_1_57_1.down c_1_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_60 : PLift (many 1 60 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_60 : Rows 1 60 61 := block c_1_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_96 : PLift (many 1 96 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_96 : Rows 1 96 132 := block c_1_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_13_0 : PLift (cut 2 13 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_13_1 : PLift (rest 2 13 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_13 : Rows 2 13 14 := single (bind c_2_13_0.down c_2_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_29 : PLift (many 2 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_29 : Rows 2 29 30 := block c_2_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_15_0 : PLift (cut 3 15 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_15_1 : PLift (rest 3 15 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_15 : Rows 3 15 16 := single (bind c_3_15_0.down c_3_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_44 : PLift (many 3 44 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_44 : Rows 3 44 47 := block c_3_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_51_0 : PLift (cut 3 51 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_51_1 : PLift (cut 3 51 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_51_2 : PLift (rest 3 51 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_51 : Rows 3 51 52 := single (bind c_3_51_0.down (bind c_3_51_1.down c_3_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_81 : PLift (many 3 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_81 : Rows 3 81 82 := block c_3_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_87 : PLift (many 3 87 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_87 : Rows 3 87 91 := block c_3_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_99_0 : PLift (cut 3 99 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_99_1 : PLift (rest 3 99 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_99 : Rows 3 99 100 := single (bind c_3_99_0.down c_3_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_39 : PLift (many 4 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_39 : Rows 4 39 40 := block c_4_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_60_0 : PLift (cut 4 60 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_60_1 : PLift (rest 4 60 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_60 : Rows 4 60 61 := single (bind c_4_60_0.down c_4_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_95 : PLift (many 4 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_95 : Rows 4 95 96 := block c_4_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_1 : PLift (many 5 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_1 : Rows 5 1 2 := block c_5_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_14_0 : PLift (cut 5 14 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_14_1 : PLift (rest 5 14 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_14 : Rows 5 14 15 := single (bind c_5_14_0.down c_5_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_19_0 : PLift (cut 5 19 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_19_1 : PLift (rest 5 19 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_19 : Rows 5 19 20 := single (bind c_5_19_0.down c_5_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_23 : PLift (many 5 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_23 : Rows 5 23 24 := block c_5_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_27_0 : PLift (cut 5 27 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_27_1 : PLift (cut 5 27 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_27_2 : PLift (cut 5 27 30 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_27_3 : PLift (cut 5 27 32 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_27_4 : PLift (rest 5 27 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_27 : Rows 5 27 28 := single (bind c_5_27_0.down (bind c_5_27_1.down (bind c_5_27_2.down (bind c_5_27_3.down c_5_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_40_0 : PLift (cut 5 40 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_40_1 : PLift (rest 5 40 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_40 : Rows 5 40 41 := single (bind c_5_40_0.down c_5_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_56_0 : PLift (cut 5 56 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_56_1 : PLift (cut 5 56 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_56_2 : PLift (cut 5 56 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_56_3 : PLift (cut 5 56 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_56_4 : PLift (rest 5 56 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_56 : Rows 5 56 57 := single (bind c_5_56_0.down (bind c_5_56_1.down (bind c_5_56_2.down (bind c_5_56_3.down c_5_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_4_0 : PLift (cut 6 4 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_4_1 : PLift (cut 6 4 21 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_4_2 : PLift (rest 6 4 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_4 : Rows 6 4 5 := single (bind c_6_4_0.down (bind c_6_4_1.down c_6_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_31 : PLift (many 6 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_31 : Rows 6 31 32 := block c_6_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_32_0 : PLift (cut 6 32 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_32_1 : PLift (cut 6 32 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_32_2 : PLift (rest 6 32 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_32 : Rows 6 32 33 := single (bind c_6_32_0.down (bind c_6_32_1.down c_6_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_35_0 : PLift (cut 6 35 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_35_1 : PLift (rest 6 35 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_35 : Rows 6 35 36 := single (bind c_6_35_0.down c_6_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_68_0 : PLift (cut 6 68 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_68_1 : PLift (cut 6 68 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_68_2 : PLift (rest 6 68 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_68 : Rows 6 68 69 := single (bind c_6_68_0.down (bind c_6_68_1.down c_6_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_15_0 : PLift (cut 7 15 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_15_1 : PLift (cut 7 15 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_15_2 : PLift (cut 7 15 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_15_3 : PLift (cut 7 15 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_15_4 : PLift (cut 7 15 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_15_5 : PLift (rest 7 15 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_15 : Rows 7 15 16 := single (bind c_7_15_0.down (bind c_7_15_1.down (bind c_7_15_2.down (bind c_7_15_3.down (bind c_7_15_4.down c_7_15_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_0 : PLift (cut 7 30 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_1 : PLift (cut 7 30 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_2 : PLift (cut 7 30 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_3 : PLift (cut 7 30 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_4 : PLift (cut 7 30 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_5 : PLift (cut 7 30 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_6 : PLift (cut 7 30 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_7 : PLift (cut 7 30 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_8 : PLift (cut 7 30 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_9 : PLift (cut 7 30 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_10 : PLift (cut 7 30 33 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_30_11 : PLift (rest 7 30 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_30 : Rows 7 30 31 := single (bind c_7_30_0.down (bind c_7_30_1.down (bind c_7_30_2.down (bind c_7_30_3.down (bind c_7_30_4.down (bind c_7_30_5.down (bind c_7_30_6.down (bind c_7_30_7.down (bind c_7_30_8.down (bind c_7_30_9.down (bind c_7_30_10.down c_7_30_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_40_0 : PLift (cut 7 40 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_40_1 : PLift (rest 7 40 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_40 : Rows 7 40 41 := single (bind c_7_40_0.down c_7_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_44_0 : PLift (cut 7 44 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_44_1 : PLift (cut 7 44 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_44_2 : PLift (cut 7 44 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_44_3 : PLift (rest 7 44 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_44 : Rows 7 44 45 := single (bind c_7_44_0.down (bind c_7_44_1.down (bind c_7_44_2.down c_7_44_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_45 : PLift (many 7 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_45 : Rows 7 45 46 := block c_7_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_67_0 : PLift (cut 7 67 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_67_1 : PLift (cut 7 67 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_67_2 : PLift (cut 7 67 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_67_3 : PLift (cut 7 67 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_67_4 : PLift (cut 7 67 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_67_5 : PLift (cut 7 67 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_67_6 : PLift (rest 7 67 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_67 : Rows 7 67 68 := single (bind c_7_67_0.down (bind c_7_67_1.down (bind c_7_67_2.down (bind c_7_67_3.down (bind c_7_67_4.down (bind c_7_67_5.down c_7_67_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_72_0 : PLift (cut 7 72 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_72_1 : PLift (rest 7 72 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_72 : Rows 7 72 73 := single (bind c_7_72_0.down c_7_72_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_0 : PLift (cut 8 33 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_1 : PLift (cut 8 33 1 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_2 : PLift (cut 8 33 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_3 : PLift (cut 8 33 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_4 : PLift (cut 8 33 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_5 : PLift (cut 8 33 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_6 : PLift (cut 8 33 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_7 : PLift (cut 8 33 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_8 : PLift (cut 8 33 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_33_9 : PLift (rest 8 33 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_33 : Rows 8 33 34 := single (bind c_8_33_0.down (bind c_8_33_1.down (bind c_8_33_2.down (bind c_8_33_3.down (bind c_8_33_4.down (bind c_8_33_5.down (bind c_8_33_6.down (bind c_8_33_7.down (bind c_8_33_8.down c_8_33_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_37 : PLift (many 8 37 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_37 : Rows 8 37 39 := block c_8_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_40_0 : PLift (cut 8 40 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_40_1 : PLift (rest 8 40 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_40 : Rows 8 40 41 := single (bind c_8_40_0.down c_8_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_46 : PLift (many 8 46 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_46 : Rows 8 46 50 := block c_8_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_37 : PLift (many 9 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_37 : Rows 9 37 38 := block c_9_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_40 : PLift (many 9 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_40 : Rows 9 40 41 := block c_9_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_47 : PLift (many 9 47 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_47 : Rows 9 47 51 := block c_9_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_63 : PLift (many 9 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_63 : Rows 9 63 64 := block c_9_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_83 : PLift (many 9 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_83 : Rows 9 83 84 := block c_9_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_106 : PLift (many 9 106 34 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_106 : Rows 9 106 140 := block c_9_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_1 : PLift (many 10 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_1 : Rows 10 1 2 := block c_10_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_38_0 : PLift (cut 10 38 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_38_1 : PLift (rest 10 38 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_38 : Rows 10 38 39 := single (bind c_10_38_0.down c_10_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_51_0 : PLift (cut 10 51 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_51_1 : PLift (cut 10 51 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_51_2 : PLift (cut 10 51 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_51_3 : PLift (rest 10 51 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_51 : Rows 10 51 52 := single (bind c_10_51_0.down (bind c_10_51_1.down (bind c_10_51_2.down c_10_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_63_0 : PLift (cut 10 63 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_63_1 : PLift (cut 10 63 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_63_2 : PLift (cut 10 63 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_63_3 : PLift (cut 10 63 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_63_4 : PLift (rest 10 63 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_63 : Rows 10 63 64 := single (bind c_10_63_0.down (bind c_10_63_1.down (bind c_10_63_2.down (bind c_10_63_3.down c_10_63_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_100 : PLift (many 10 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_100 : Rows 10 100 101 := block c_10_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_101 : PLift (many 10 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_101 : Rows 10 101 102 := block c_10_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_8_0 : PLift (cut 11 8 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_8_1 : PLift (cut 11 8 17 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_8_2 : PLift (rest 11 8 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_8 : Rows 11 8 9 := single (bind c_11_8_0.down (bind c_11_8_1.down c_11_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_12 : PLift (many 11 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_12 : Rows 11 12 13 := block c_11_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_31_0 : PLift (cut 11 31 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_31_1 : PLift (rest 11 31 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_31 : Rows 11 31 32 := single (bind c_11_31_0.down c_11_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_44_0 : PLift (cut 11 44 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_44_1 : PLift (cut 11 44 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_44_2 : PLift (rest 11 44 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_44 : Rows 11 44 45 := single (bind c_11_44_0.down (bind c_11_44_1.down c_11_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_65_0 : PLift (cut 11 65 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_65_1 : PLift (cut 11 65 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_65_2 : PLift (rest 11 65 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_65 : Rows 11 65 66 := single (bind c_11_65_0.down (bind c_11_65_1.down c_11_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_3_0 : PLift (cut 12 3 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_3_1 : PLift (cut 12 3 6 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_3_2 : PLift (rest 12 3 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_3 : Rows 12 3 4 := single (bind c_12_3_0.down (bind c_12_3_1.down c_12_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_13_0 : PLift (cut 12 13 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_13_1 : PLift (cut 12 13 3 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_13_2 : PLift (rest 12 13 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_13 : Rows 12 13 14 := single (bind c_12_13_0.down (bind c_12_13_1.down c_12_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_21_0 : PLift (cut 12 21 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_21_1 : PLift (cut 12 21 13 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_21_2 : PLift (rest 12 21 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_21 : Rows 12 21 22 := single (bind c_12_21_0.down (bind c_12_21_1.down c_12_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_33_0 : PLift (cut 12 33 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_33_1 : PLift (rest 12 33 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_33 : Rows 12 33 34 := single (bind c_12_33_0.down c_12_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_36_0 : PLift (cut 12 36 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_36_1 : PLift (cut 12 36 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_36_2 : PLift (rest 12 36 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_36 : Rows 12 36 37 := single (bind c_12_36_0.down (bind c_12_36_1.down c_12_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_47_0 : PLift (cut 12 47 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_47_1 : PLift (cut 12 47 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_47_2 : PLift (cut 12 47 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_47_3 : PLift (cut 12 47 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_47_4 : PLift (rest 12 47 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_47 : Rows 12 47 48 := single (bind c_12_47_0.down (bind c_12_47_1.down (bind c_12_47_2.down (bind c_12_47_3.down c_12_47_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_56_0 : PLift (cut 12 56 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_56_1 : PLift (rest 12 56 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_56 : Rows 12 56 57 := single (bind c_12_56_0.down c_12_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_64 : PLift (many 12 64 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_64 : Rows 12 64 65 := block c_12_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_68 : PLift (many 12 68 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_68 : Rows 12 68 69 := block c_12_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_98_0 : PLift (cut 12 98 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_98_1 : PLift (cut 12 98 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_98_2 : PLift (cut 12 98 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_98_3 : PLift (rest 12 98 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_98 : Rows 12 98 99 := single (bind c_12_98_0.down (bind c_12_98_1.down (bind c_12_98_2.down c_12_98_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_0_0 : PLift (cut 13 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_0_1 : PLift (cut 13 0 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_0_2 : PLift (cut 13 0 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_0_3 : PLift (cut 13 0 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_0_4 : PLift (cut 13 0 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_0_5 : PLift (rest 13 0 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_0 : Rows 13 0 1 := single (bind c_13_0_0.down (bind c_13_0_1.down (bind c_13_0_2.down (bind c_13_0_3.down (bind c_13_0_4.down c_13_0_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_8_0 : PLift (cut 13 8 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_8_1 : PLift (rest 13 8 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_8 : Rows 13 8 9 := single (bind c_13_8_0.down c_13_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_0 : PLift (cut 13 38 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_1 : PLift (cut 13 38 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_2 : PLift (cut 13 38 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_3 : PLift (cut 13 38 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_4 : PLift (cut 13 38 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_5 : PLift (cut 13 38 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_6 : PLift (cut 13 38 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_38_7 : PLift (rest 13 38 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_38 : Rows 13 38 39 := single (bind c_13_38_0.down (bind c_13_38_1.down (bind c_13_38_2.down (bind c_13_38_3.down (bind c_13_38_4.down (bind c_13_38_5.down (bind c_13_38_6.down c_13_38_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_41_0 : PLift (cut 13 41 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_41_1 : PLift (cut 13 41 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_41_2 : PLift (cut 13 41 6 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_41_3 : PLift (rest 13 41 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_41 : Rows 13 41 42 := single (bind c_13_41_0.down (bind c_13_41_1.down (bind c_13_41_2.down c_13_41_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_81 : PLift (many 13 81 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_81 : Rows 13 81 83 := block c_13_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_96 : PLift (many 13 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_96 : Rows 13 96 98 := block c_13_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_1 : PLift (many 14 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_1 : Rows 14 1 2 := block c_14_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_2_0 : PLift (cut 14 2 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_2_1 : PLift (rest 14 2 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_2 : Rows 14 2 3 := single (bind c_14_2_0.down c_14_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_0 : PLift (cut 14 7 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_1 : PLift (cut 14 7 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_2 : PLift (cut 14 7 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_3 : PLift (cut 14 7 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_4 : PLift (cut 14 7 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_5 : PLift (cut 14 7 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_6 : PLift (cut 14 7 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_7 : PLift (cut 14 7 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_7_8 : PLift (rest 14 7 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_7 : Rows 14 7 8 := single (bind c_14_7_0.down (bind c_14_7_1.down (bind c_14_7_2.down (bind c_14_7_3.down (bind c_14_7_4.down (bind c_14_7_5.down (bind c_14_7_6.down (bind c_14_7_7.down c_14_7_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_18_0 : PLift (cut 14 18 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_18_1 : PLift (cut 14 18 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_18_2 : PLift (cut 14 18 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_18_3 : PLift (cut 14 18 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_18_4 : PLift (cut 14 18 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_18_5 : PLift (rest 14 18 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_18 : Rows 14 18 19 := single (bind c_14_18_0.down (bind c_14_18_1.down (bind c_14_18_2.down (bind c_14_18_3.down (bind c_14_18_4.down c_14_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_25_0 : PLift (cut 14 25 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_25_1 : PLift (rest 14 25 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_25 : Rows 14 25 26 := single (bind c_14_25_0.down c_14_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_30 : PLift (many 14 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_30 : Rows 14 30 31 := block c_14_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_42 : PLift (many 14 42 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_42 : Rows 14 42 44 := block c_14_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_15_0 : PLift (cut 15 15 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_15_1 : PLift (cut 15 15 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_15_2 : PLift (cut 15 15 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_15_3 : PLift (cut 15 15 33 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_15_4 : PLift (cut 15 15 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_15_5 : PLift (rest 15 15 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_15 : Rows 15 15 16 := single (bind c_15_15_0.down (bind c_15_15_1.down (bind c_15_15_2.down (bind c_15_15_3.down (bind c_15_15_4.down c_15_15_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_24 : PLift (many 15 24 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_24 : Rows 15 24 26 := block c_15_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_56_0 : PLift (cut 15 56 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_56_1 : PLift (cut 15 56 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_56_2 : PLift (cut 15 56 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_56_3 : PLift (cut 15 56 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_56_4 : PLift (rest 15 56 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_56 : Rows 15 56 57 := single (bind c_15_56_0.down (bind c_15_56_1.down (bind c_15_56_2.down (bind c_15_56_3.down c_15_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_57_0 : PLift (cut 15 57 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_57_1 : PLift (rest 15 57 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_57 : Rows 15 57 58 := single (bind c_15_57_0.down c_15_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_14_0 : PLift (cut 16 14 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_14_1 : PLift (rest 16 14 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_14 : Rows 16 14 15 := single (bind c_16_14_0.down c_16_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_26_0 : PLift (cut 16 26 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_26_1 : PLift (cut 16 26 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_26_2 : PLift (rest 16 26 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_26 : Rows 16 26 27 := single (bind c_16_26_0.down (bind c_16_26_1.down c_16_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_90 : PLift (many 16 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_90 : Rows 16 90 92 := block c_16_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_103_0 : PLift (cut 16 103 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_103_1 : PLift (rest 16 103 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_103 : Rows 16 103 104 := single (bind c_16_103_0.down c_16_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_2_0 : PLift (cut 17 2 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_2_1 : PLift (cut 17 2 12 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_2_2 : PLift (rest 17 2 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_2 : Rows 17 2 3 := single (bind c_17_2_0.down (bind c_17_2_1.down c_17_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_4_0 : PLift (cut 17 4 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_4_1 : PLift (cut 17 4 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_4_2 : PLift (rest 17 4 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_4 : Rows 17 4 5 := single (bind c_17_4_0.down (bind c_17_4_1.down c_17_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_20_0 : PLift (cut 17 20 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_20_1 : PLift (rest 17 20 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_20 : Rows 17 20 21 := single (bind c_17_20_0.down c_17_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_36_0 : PLift (cut 17 36 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_36_1 : PLift (rest 17 36 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_36 : Rows 17 36 37 := single (bind c_17_36_0.down c_17_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_40_0 : PLift (cut 17 40 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_40_1 : PLift (cut 17 40 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_40_2 : PLift (cut 17 40 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_40_3 : PLift (rest 17 40 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_40 : Rows 17 40 41 := single (bind c_17_40_0.down (bind c_17_40_1.down (bind c_17_40_2.down c_17_40_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_46 : PLift (many 17 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_46 : Rows 17 46 47 := block c_17_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_51_0 : PLift (cut 17 51 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_51_1 : PLift (cut 17 51 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_51_2 : PLift (cut 17 51 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_51_3 : PLift (cut 17 51 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_51_4 : PLift (rest 17 51 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_51 : Rows 17 51 52 := single (bind c_17_51_0.down (bind c_17_51_1.down (bind c_17_51_2.down (bind c_17_51_3.down c_17_51_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_58_0 : PLift (cut 17 58 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_58_1 : PLift (rest 17 58 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_58 : Rows 17 58 59 := single (bind c_17_58_0.down c_17_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_68 : PLift (many 17 68 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_68 : Rows 17 68 69 := block c_17_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_69_0 : PLift (cut 17 69 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_69_1 : PLift (rest 17 69 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_69 : Rows 17 69 70 := single (bind c_17_69_0.down c_17_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_1_0 : PLift (cut 18 1 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_1_1 : PLift (rest 18 1 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_1 : Rows 18 1 2 := single (bind c_18_1_0.down c_18_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_21_0 : PLift (cut 18 21 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_21_1 : PLift (cut 18 21 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_21_2 : PLift (cut 18 21 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_21_3 : PLift (cut 18 21 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_21_4 : PLift (rest 18 21 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_21 : Rows 18 21 22 := single (bind c_18_21_0.down (bind c_18_21_1.down (bind c_18_21_2.down (bind c_18_21_3.down c_18_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_29 : PLift (many 18 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_29 : Rows 18 29 30 := block c_18_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_64 : PLift (many 18 64 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_64 : Rows 18 64 67 := block c_18_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_67 : PLift (many 18 67 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_67 : Rows 18 67 69 := block c_18_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_2_0 : PLift (cut 19 2 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_2_1 : PLift (rest 19 2 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_2 : Rows 19 2 3 := single (bind c_19_2_0.down c_19_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_40 : PLift (many 19 40 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_40 : Rows 19 40 42 := block c_19_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_57_0 : PLift (cut 19 57 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_57_1 : PLift (rest 19 57 2 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_57 : Rows 19 57 58 := single (bind c_19_57_0.down c_19_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_58 : PLift (many 19 58 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_58 : Rows 19 58 64 := block c_19_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_74 : PLift (many 19 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_74 : Rows 19 74 75 := block c_19_74.down

end KThree.SupportBatch3
