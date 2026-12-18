import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_14_0 : PLift (cut 0 14 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_14_1 : PLift (cut 0 14 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_14_2 : PLift (rest 0 14 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_14 : Rows 0 14 15 := single (bind c_0_14_0.down (bind c_0_14_1.down c_0_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_22_0 : PLift (cut 0 22 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_22_1 : PLift (rest 0 22 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_22 : Rows 0 22 23 := single (bind c_0_22_0.down c_0_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_50 : PLift (many 0 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_50 : Rows 0 50 51 := block c_0_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_52 : PLift (many 0 52 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_52 : Rows 0 52 58 := block c_0_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_29_0 : PLift (cut 1 29 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_29_1 : PLift (rest 1 29 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_29 : Rows 1 29 30 := single (bind c_1_29_0.down c_1_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_34 : PLift (many 1 34 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_34 : Rows 1 34 37 := block c_1_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_41 : PLift (many 1 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_41 : Rows 1 41 42 := block c_1_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_42_0 : PLift (cut 1 42 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_42_1 : PLift (cut 1 42 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_42_2 : PLift (cut 1 42 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_42_3 : PLift (cut 1 42 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_42_4 : PLift (rest 1 42 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_42 : Rows 1 42 43 := single (bind c_1_42_0.down (bind c_1_42_1.down (bind c_1_42_2.down (bind c_1_42_3.down c_1_42_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_49_0 : PLift (cut 1 49 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_49_1 : PLift (rest 1 49 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_49 : Rows 1 49 50 := single (bind c_1_49_0.down c_1_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_20 : PLift (many 2 20 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_20 : Rows 2 20 22 := block c_2_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_24 : PLift (many 2 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_24 : Rows 2 24 25 := block c_2_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_35_0 : PLift (cut 2 35 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_35_1 : PLift (rest 2 35 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_35 : Rows 2 35 36 := single (bind c_2_35_0.down c_2_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_46_0 : PLift (cut 2 46 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_46_1 : PLift (cut 2 46 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_46_2 : PLift (rest 2 46 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_46 : Rows 2 46 47 := single (bind c_2_46_0.down (bind c_2_46_1.down c_2_46_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_51_0 : PLift (cut 2 51 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_51_1 : PLift (rest 2 51 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_51 : Rows 2 51 52 := single (bind c_2_51_0.down c_2_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_66 : PLift (many 2 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_66 : Rows 2 66 67 := block c_2_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_84 : PLift (many 2 84 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_84 : Rows 2 84 90 := block c_2_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_2_0 : PLift (cut 3 2 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_2_1 : PLift (rest 3 2 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_2 : Rows 3 2 3 := single (bind c_3_2_0.down c_3_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_31_0 : PLift (cut 3 31 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_31_1 : PLift (cut 3 31 16 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_31_2 : PLift (rest 3 31 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_31 : Rows 3 31 32 := single (bind c_3_31_0.down (bind c_3_31_1.down c_3_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_33_0 : PLift (cut 3 33 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_33_1 : PLift (cut 3 33 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_33_2 : PLift (cut 3 33 20 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_33_3 : PLift (cut 3 33 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_33_4 : PLift (rest 3 33 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_33 : Rows 3 33 34 := single (bind c_3_33_0.down (bind c_3_33_1.down (bind c_3_33_2.down (bind c_3_33_3.down c_3_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_42 : PLift (many 3 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_42 : Rows 3 42 43 := block c_3_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_55_0 : PLift (cut 3 55 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_55_1 : PLift (rest 3 55 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_55 : Rows 3 55 56 := single (bind c_3_55_0.down c_3_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_91_0 : PLift (cut 3 91 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_91_1 : PLift (rest 3 91 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_91 : Rows 3 91 92 := single (bind c_3_91_0.down c_3_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_6_0 : PLift (cut 4 6 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_6_1 : PLift (cut 4 6 20 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_6_2 : PLift (rest 4 6 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_6 : Rows 4 6 7 := single (bind c_4_6_0.down (bind c_4_6_1.down c_4_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_26_0 : PLift (cut 4 26 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_26_1 : PLift (cut 4 26 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_26_2 : PLift (rest 4 26 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_26 : Rows 4 26 27 := single (bind c_4_26_0.down (bind c_4_26_1.down c_4_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_45_0 : PLift (cut 4 45 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_45_1 : PLift (cut 4 45 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_45_2 : PLift (cut 4 45 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_45_3 : PLift (cut 4 45 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_45_4 : PLift (cut 4 45 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_45_5 : PLift (cut 4 45 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_45_6 : PLift (rest 4 45 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_45 : Rows 4 45 46 := single (bind c_4_45_0.down (bind c_4_45_1.down (bind c_4_45_2.down (bind c_4_45_3.down (bind c_4_45_4.down (bind c_4_45_5.down c_4_45_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_68 : PLift (many 4 68 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_68 : Rows 4 68 71 := block c_4_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_75 : PLift (many 4 75 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_75 : Rows 4 75 77 := block c_4_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_88_0 : PLift (cut 4 88 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_88_1 : PLift (rest 4 88 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_88 : Rows 4 88 89 := single (bind c_4_88_0.down c_4_88_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_94_0 : PLift (cut 4 94 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_94_1 : PLift (rest 4 94 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_94 : Rows 4 94 95 := single (bind c_4_94_0.down c_4_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_20 : PLift (many 5 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_20 : Rows 5 20 21 := block c_5_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_37_0 : PLift (cut 5 37 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_37_1 : PLift (rest 5 37 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_37 : Rows 5 37 38 := single (bind c_5_37_0.down c_5_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_52 : PLift (many 5 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_52 : Rows 5 52 53 := block c_5_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_63_0 : PLift (cut 5 63 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_63_1 : PLift (cut 5 63 3 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_63_2 : PLift (cut 5 63 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_63_3 : PLift (cut 5 63 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_63_4 : PLift (cut 5 63 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_63_5 : PLift (rest 5 63 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_63 : Rows 5 63 64 := single (bind c_5_63_0.down (bind c_5_63_1.down (bind c_5_63_2.down (bind c_5_63_3.down (bind c_5_63_4.down c_5_63_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_73 : PLift (many 5 73 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_73 : Rows 5 73 75 := block c_5_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_22_0 : PLift (cut 6 22 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_22_1 : PLift (rest 6 22 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_22 : Rows 6 22 23 := single (bind c_6_22_0.down c_6_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_23_0 : PLift (cut 6 23 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_23_1 : PLift (cut 6 23 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_23_2 : PLift (rest 6 23 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_23 : Rows 6 23 24 := single (bind c_6_23_0.down (bind c_6_23_1.down c_6_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_25 : PLift (many 6 25 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_25 : Rows 6 25 27 := block c_6_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_54 : PLift (many 6 54 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_54 : Rows 6 54 57 := block c_6_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_3_0 : PLift (cut 7 3 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_3_1 : PLift (cut 7 3 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_3_2 : PLift (rest 7 3 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_3 : Rows 7 3 4 := single (bind c_7_3_0.down (bind c_7_3_1.down c_7_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_21_0 : PLift (cut 7 21 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_21_1 : PLift (cut 7 21 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_21_2 : PLift (cut 7 21 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_21_3 : PLift (cut 7 21 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_21_4 : PLift (cut 7 21 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_21_5 : PLift (rest 7 21 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_21 : Rows 7 21 22 := single (bind c_7_21_0.down (bind c_7_21_1.down (bind c_7_21_2.down (bind c_7_21_3.down (bind c_7_21_4.down c_7_21_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_22 : PLift (many 7 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_22 : Rows 7 22 23 := block c_7_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_0 : PLift (cut 7 27 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_1 : PLift (cut 7 27 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_2 : PLift (cut 7 27 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_3 : PLift (cut 7 27 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_4 : PLift (cut 7 27 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_5 : PLift (cut 7 27 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_6 : PLift (cut 7 27 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_7 : PLift (cut 7 27 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_8 : PLift (cut 7 27 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_9 : PLift (cut 7 27 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_10 : PLift (cut 7 27 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_27_11 : PLift (rest 7 27 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_27 : Rows 7 27 28 := single (bind c_7_27_0.down (bind c_7_27_1.down (bind c_7_27_2.down (bind c_7_27_3.down (bind c_7_27_4.down (bind c_7_27_5.down (bind c_7_27_6.down (bind c_7_27_7.down (bind c_7_27_8.down (bind c_7_27_9.down (bind c_7_27_10.down c_7_27_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_53_0 : PLift (cut 7 53 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_53_1 : PLift (cut 7 53 3 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_53_2 : PLift (cut 7 53 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_53_3 : PLift (cut 7 53 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_53_4 : PLift (cut 7 53 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_53_5 : PLift (rest 7 53 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_53 : Rows 7 53 54 := single (bind c_7_53_0.down (bind c_7_53_1.down (bind c_7_53_2.down (bind c_7_53_3.down (bind c_7_53_4.down c_7_53_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_96 : PLift (many 7 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_96 : Rows 7 96 97 := block c_7_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_99 : PLift (many 7 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_99 : Rows 7 99 100 := block c_7_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_100_0 : PLift (cut 7 100 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_100_1 : PLift (cut 7 100 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_100_2 : PLift (rest 7 100 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_100 : Rows 7 100 101 := single (bind c_7_100_0.down (bind c_7_100_1.down c_7_100_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_15_0 : PLift (cut 8 15 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_15_1 : PLift (cut 8 15 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_15_2 : PLift (cut 8 15 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_15_3 : PLift (rest 8 15 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_15 : Rows 8 15 16 := single (bind c_8_15_0.down (bind c_8_15_1.down (bind c_8_15_2.down c_8_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_17_0 : PLift (cut 8 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_17_1 : PLift (cut 8 17 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_17_2 : PLift (cut 8 17 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_17_3 : PLift (cut 8 17 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_17_4 : PLift (rest 8 17 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_17 : Rows 8 17 18 := single (bind c_8_17_0.down (bind c_8_17_1.down (bind c_8_17_2.down (bind c_8_17_3.down c_8_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_19_0 : PLift (cut 8 19 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_19_1 : PLift (cut 8 19 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_19_2 : PLift (cut 8 19 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_19_3 : PLift (rest 8 19 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_19 : Rows 8 19 20 := single (bind c_8_19_0.down (bind c_8_19_1.down (bind c_8_19_2.down c_8_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_21_0 : PLift (cut 8 21 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_21_1 : PLift (cut 8 21 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_21_2 : PLift (cut 8 21 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_21_3 : PLift (cut 8 21 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_21_4 : PLift (cut 8 21 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_21_5 : PLift (cut 8 21 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_21_6 : PLift (rest 8 21 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_21 : Rows 8 21 22 := single (bind c_8_21_0.down (bind c_8_21_1.down (bind c_8_21_2.down (bind c_8_21_3.down (bind c_8_21_4.down (bind c_8_21_5.down c_8_21_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_53 : PLift (many 8 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_53 : Rows 8 53 54 := block c_8_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_56 : PLift (many 8 56 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_56 : Rows 8 56 64 := block c_8_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_67_0 : PLift (cut 8 67 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_67_1 : PLift (cut 8 67 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_67_2 : PLift (cut 8 67 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_67_3 : PLift (rest 8 67 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_67 : Rows 8 67 68 := single (bind c_8_67_0.down (bind c_8_67_1.down (bind c_8_67_2.down c_8_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_68 : PLift (many 8 68 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_8_68 : Rows 8 68 74 := block c_8_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_26_0 : PLift (cut 9 26 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_26_1 : PLift (cut 9 26 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_26_2 : PLift (cut 9 26 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_26_3 : PLift (cut 9 26 21 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_26_4 : PLift (rest 9 26 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_26 : Rows 9 26 27 := single (bind c_9_26_0.down (bind c_9_26_1.down (bind c_9_26_2.down (bind c_9_26_3.down c_9_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_52_0 : PLift (cut 9 52 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_52_1 : PLift (rest 9 52 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_52 : Rows 9 52 53 := single (bind c_9_52_0.down c_9_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_54 : PLift (many 9 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_54 : Rows 9 54 55 := block c_9_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_72 : PLift (many 9 72 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_72 : Rows 9 72 74 := block c_9_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_18_0 : PLift (cut 10 18 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_18_1 : PLift (cut 10 18 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_18_2 : PLift (rest 10 18 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_18 : Rows 10 18 19 := single (bind c_10_18_0.down (bind c_10_18_1.down c_10_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_29_0 : PLift (cut 10 29 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_29_1 : PLift (rest 10 29 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_29 : Rows 10 29 30 := single (bind c_10_29_0.down c_10_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_52_0 : PLift (cut 10 52 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_52_1 : PLift (cut 10 52 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_52_2 : PLift (cut 10 52 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_52_3 : PLift (rest 10 52 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_52 : Rows 10 52 53 := single (bind c_10_52_0.down (bind c_10_52_1.down (bind c_10_52_2.down c_10_52_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_88 : PLift (many 10 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_88 : Rows 10 88 89 := block c_10_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_4 : PLift (many 11 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_4 : Rows 11 4 5 := block c_11_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_6 : PLift (many 11 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_6 : Rows 11 6 8 := block c_11_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_9 : PLift (many 11 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_9 : Rows 11 9 10 := block c_11_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_15 : PLift (many 11 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_15 : Rows 11 15 16 := block c_11_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_17_0 : PLift (cut 11 17 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_17_1 : PLift (rest 11 17 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_17 : Rows 11 17 18 := single (bind c_11_17_0.down c_11_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_45 : PLift (many 11 45 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_45 : Rows 11 45 48 := block c_11_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_72 : PLift (many 11 72 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_72 : Rows 11 72 80 := block c_11_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_19 : PLift (many 12 19 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_19 : Rows 12 19 21 := block c_12_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_23_0 : PLift (cut 12 23 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_23_1 : PLift (rest 12 23 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_23 : Rows 12 23 24 := single (bind c_12_23_0.down c_12_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_29 : PLift (many 12 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_29 : Rows 12 29 30 := block c_12_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_76 : PLift (many 12 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_76 : Rows 12 76 77 := block c_12_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_93_0 : PLift (cut 12 93 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_93_1 : PLift (rest 12 93 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_93 : Rows 12 93 94 := single (bind c_12_93_0.down c_12_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_14_0 : PLift (cut 13 14 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_14_1 : PLift (cut 13 14 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_14_2 : PLift (cut 13 14 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_14_3 : PLift (rest 13 14 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_14 : Rows 13 14 15 := single (bind c_13_14_0.down (bind c_13_14_1.down (bind c_13_14_2.down c_13_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_21_0 : PLift (cut 13 21 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_21_1 : PLift (rest 13 21 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_21 : Rows 13 21 22 := single (bind c_13_21_0.down c_13_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_46_0 : PLift (cut 13 46 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_46_1 : PLift (cut 13 46 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_46_2 : PLift (cut 13 46 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_46_3 : PLift (rest 13 46 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_46 : Rows 13 46 47 := single (bind c_13_46_0.down (bind c_13_46_1.down (bind c_13_46_2.down c_13_46_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_50 : PLift (many 13 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_50 : Rows 13 50 51 := block c_13_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_53_0 : PLift (cut 13 53 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_53_1 : PLift (cut 13 53 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_53_2 : PLift (cut 13 53 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_53_3 : PLift (cut 13 53 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_53_4 : PLift (rest 13 53 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_53 : Rows 13 53 54 := single (bind c_13_53_0.down (bind c_13_53_1.down (bind c_13_53_2.down (bind c_13_53_3.down c_13_53_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_54_0 : PLift (cut 13 54 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_54_1 : PLift (cut 13 54 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_54_2 : PLift (cut 13 54 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_54_3 : PLift (rest 13 54 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_54 : Rows 13 54 55 := single (bind c_13_54_0.down (bind c_13_54_1.down (bind c_13_54_2.down c_13_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_0 : PLift (cut 13 60 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_1 : PLift (cut 13 60 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_2 : PLift (cut 13 60 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_3 : PLift (cut 13 60 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_4 : PLift (cut 13 60 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_5 : PLift (cut 13 60 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_6 : PLift (cut 13 60 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_60_7 : PLift (rest 13 60 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_60 : Rows 13 60 61 := single (bind c_13_60_0.down (bind c_13_60_1.down (bind c_13_60_2.down (bind c_13_60_3.down (bind c_13_60_4.down (bind c_13_60_5.down (bind c_13_60_6.down c_13_60_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_68 : PLift (many 13 68 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_68 : Rows 13 68 69 := block c_13_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_85_0 : PLift (cut 13 85 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_85_1 : PLift (cut 13 85 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_85_2 : PLift (rest 13 85 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_85 : Rows 13 85 86 := single (bind c_13_85_0.down (bind c_13_85_1.down c_13_85_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_95 : PLift (many 13 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_95 : Rows 13 95 96 := block c_13_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_100_0 : PLift (cut 13 100 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_100_1 : PLift (rest 13 100 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_100 : Rows 13 100 101 := single (bind c_13_100_0.down c_13_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_0 : PLift (cut 14 31 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_1 : PLift (cut 14 31 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_2 : PLift (cut 14 31 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_3 : PLift (cut 14 31 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_4 : PLift (cut 14 31 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_5 : PLift (cut 14 31 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_6 : PLift (cut 14 31 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_7 : PLift (cut 14 31 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_31_8 : PLift (rest 14 31 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_31 : Rows 14 31 32 := single (bind c_14_31_0.down (bind c_14_31_1.down (bind c_14_31_2.down (bind c_14_31_3.down (bind c_14_31_4.down (bind c_14_31_5.down (bind c_14_31_6.down (bind c_14_31_7.down c_14_31_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_54_0 : PLift (cut 14 54 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_54_1 : PLift (cut 14 54 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_54_2 : PLift (rest 14 54 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_54 : Rows 14 54 55 := single (bind c_14_54_0.down (bind c_14_54_1.down c_14_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_85_0 : PLift (cut 14 85 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_85_1 : PLift (rest 14 85 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_85 : Rows 14 85 86 := single (bind c_14_85_0.down c_14_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_0 : PLift (cut 15 1 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_1 : PLift (cut 15 1 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_2 : PLift (cut 15 1 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_3 : PLift (cut 15 1 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_4 : PLift (cut 15 1 22 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_5 : PLift (cut 15 1 34 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_6 : PLift (cut 15 1 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_1_7 : PLift (rest 15 1 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_1 : Rows 15 1 2 := single (bind c_15_1_0.down (bind c_15_1_1.down (bind c_15_1_2.down (bind c_15_1_3.down (bind c_15_1_4.down (bind c_15_1_5.down (bind c_15_1_6.down c_15_1_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_23_0 : PLift (cut 15 23 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_23_1 : PLift (rest 15 23 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_23 : Rows 15 23 24 := single (bind c_15_23_0.down c_15_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_32_0 : PLift (cut 15 32 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_32_1 : PLift (rest 15 32 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_32 : Rows 15 32 33 := single (bind c_15_32_0.down c_15_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_65_0 : PLift (cut 15 65 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_65_1 : PLift (cut 15 65 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_65_2 : PLift (rest 15 65 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_65 : Rows 15 65 66 := single (bind c_15_65_0.down (bind c_15_65_1.down c_15_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_95 : PLift (many 15 95 41 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_95 : Rows 15 95 136 := block c_15_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_42_0 : PLift (cut 16 42 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_42_1 : PLift (cut 16 42 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_42_2 : PLift (rest 16 42 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_42 : Rows 16 42 43 := single (bind c_16_42_0.down (bind c_16_42_1.down c_16_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_46_0 : PLift (cut 16 46 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_46_1 : PLift (rest 16 46 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_46 : Rows 16 46 47 := single (bind c_16_46_0.down c_16_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_59 : PLift (many 16 59 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_59 : Rows 16 59 60 := block c_16_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_63_0 : PLift (cut 16 63 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_63_1 : PLift (rest 16 63 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_63 : Rows 16 63 64 := single (bind c_16_63_0.down c_16_63_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_65_0 : PLift (cut 16 65 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_65_1 : PLift (rest 16 65 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_65 : Rows 16 65 66 := single (bind c_16_65_0.down c_16_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_92 : PLift (many 16 92 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_92 : Rows 16 92 94 := block c_16_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_5_0 : PLift (cut 17 5 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_5_1 : PLift (rest 17 5 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_5 : Rows 17 5 6 := single (bind c_17_5_0.down c_17_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_15_0 : PLift (cut 17 15 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_15_1 : PLift (rest 17 15 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_15 : Rows 17 15 16 := single (bind c_17_15_0.down c_17_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_53_0 : PLift (cut 17 53 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_53_1 : PLift (cut 17 53 3 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_53_2 : PLift (cut 17 53 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_53_3 : PLift (cut 17 53 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_53_4 : PLift (rest 17 53 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_53 : Rows 17 53 54 := single (bind c_17_53_0.down (bind c_17_53_1.down (bind c_17_53_2.down (bind c_17_53_3.down c_17_53_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_63_0 : PLift (cut 17 63 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_63_1 : PLift (cut 17 63 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_63_2 : PLift (cut 17 63 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_63_3 : PLift (cut 17 63 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_63_4 : PLift (rest 17 63 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_63 : Rows 17 63 64 := single (bind c_17_63_0.down (bind c_17_63_1.down (bind c_17_63_2.down (bind c_17_63_3.down c_17_63_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_66_0 : PLift (cut 17 66 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_66_1 : PLift (cut 17 66 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_66_2 : PLift (cut 17 66 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_66_3 : PLift (rest 17 66 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_66 : Rows 17 66 67 := single (bind c_17_66_0.down (bind c_17_66_1.down (bind c_17_66_2.down c_17_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_9_0 : PLift (cut 18 9 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_9_1 : PLift (cut 18 9 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_9_2 : PLift (rest 18 9 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_9 : Rows 18 9 10 := single (bind c_18_9_0.down (bind c_18_9_1.down c_18_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_11_0 : PLift (cut 18 11 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_11_1 : PLift (cut 18 11 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_11_2 : PLift (cut 18 11 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_11_3 : PLift (rest 18 11 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_11 : Rows 18 11 12 := single (bind c_18_11_0.down (bind c_18_11_1.down (bind c_18_11_2.down c_18_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_12 : PLift (many 18 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_12 : Rows 18 12 13 := block c_18_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_19_0 : PLift (cut 18 19 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_19_1 : PLift (cut 18 19 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_19_2 : PLift (cut 18 19 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_19_3 : PLift (cut 18 19 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_19_4 : PLift (cut 18 19 20 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_19_5 : PLift (rest 18 19 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_19 : Rows 18 19 20 := single (bind c_18_19_0.down (bind c_18_19_1.down (bind c_18_19_2.down (bind c_18_19_3.down (bind c_18_19_4.down c_18_19_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_13_0 : PLift (cut 19 13 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_13_1 : PLift (rest 19 13 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_13 : Rows 19 13 14 := single (bind c_19_13_0.down c_19_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_19_0 : PLift (cut 19 19 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_19_1 : PLift (rest 19 19 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_19 : Rows 19 19 20 := single (bind c_19_19_0.down c_19_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_44_0 : PLift (cut 19 44 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_44_1 : PLift (cut 19 44 5 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_44_2 : PLift (rest 19 44 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_44 : Rows 19 44 45 := single (bind c_19_44_0.down (bind c_19_44_1.down c_19_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_95_0 : PLift (cut 19 95 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_95_1 : PLift (rest 19 95 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_95 : Rows 19 95 96 := single (bind c_19_95_0.down c_19_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_96 : PLift (many 19 96 40 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_96 : Rows 19 96 136 := block c_19_96.down

end KThree.SupportBatch3
