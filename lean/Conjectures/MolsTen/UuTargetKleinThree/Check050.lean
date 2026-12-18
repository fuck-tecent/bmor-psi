import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_1_0 : PLift (cut 45 1 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_1_1 : PLift (rest 45 1 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_1 : Rows 45 1 2 := single (bind c_45_1_0.down c_45_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_8 : PLift (many 45 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_8 : Rows 45 8 9 := block c_45_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_24_0 : PLift (cut 45 24 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_24_1 : PLift (cut 45 24 18 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_24_2 : PLift (rest 45 24 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_24 : Rows 45 24 25 := single (bind c_45_24_0.down (bind c_45_24_1.down c_45_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_34_0 : PLift (cut 45 34 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_34_1 : PLift (cut 45 34 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_34_2 : PLift (cut 45 34 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_34_3 : PLift (cut 45 34 35 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_34_4 : PLift (rest 45 34 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_34 : Rows 45 34 35 := single (bind c_45_34_0.down (bind c_45_34_1.down (bind c_45_34_2.down (bind c_45_34_3.down c_45_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_36 : PLift (many 45 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_36 : Rows 45 36 37 := block c_45_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_0 : PLift (cut 45 71 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_1 : PLift (cut 45 71 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_2 : PLift (cut 45 71 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_3 : PLift (cut 45 71 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_4 : PLift (cut 45 71 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_5 : PLift (cut 45 71 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_6 : PLift (cut 45 71 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_71_7 : PLift (rest 45 71 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_71 : Rows 45 71 72 := single (bind c_45_71_0.down (bind c_45_71_1.down (bind c_45_71_2.down (bind c_45_71_3.down (bind c_45_71_4.down (bind c_45_71_5.down (bind c_45_71_6.down c_45_71_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_11_0 : PLift (cut 46 11 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_11_1 : PLift (rest 46 11 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_11 : Rows 46 11 12 := single (bind c_46_11_0.down c_46_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_22_0 : PLift (cut 46 22 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_22_1 : PLift (cut 46 22 26 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_22_2 : PLift (cut 46 22 41 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_22_3 : PLift (rest 46 22 51 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_22 : Rows 46 22 23 := single (bind c_46_22_0.down (bind c_46_22_1.down (bind c_46_22_2.down c_46_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_23_0 : PLift (cut 46 23 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_23_1 : PLift (cut 46 23 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_23_2 : PLift (cut 46 23 29 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_23_3 : PLift (cut 46 23 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_23_4 : PLift (cut 46 23 44 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_23_5 : PLift (rest 46 23 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_23 : Rows 46 23 24 := single (bind c_46_23_0.down (bind c_46_23_1.down (bind c_46_23_2.down (bind c_46_23_3.down (bind c_46_23_4.down c_46_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_27_0 : PLift (cut 46 27 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_27_1 : PLift (cut 46 27 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_27_2 : PLift (cut 46 27 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_27_3 : PLift (cut 46 27 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_27_4 : PLift (rest 46 27 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_27 : Rows 46 27 28 := single (bind c_46_27_0.down (bind c_46_27_1.down (bind c_46_27_2.down (bind c_46_27_3.down c_46_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_61_0 : PLift (cut 46 61 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_61_1 : PLift (rest 46 61 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_61 : Rows 46 61 62 := single (bind c_46_61_0.down c_46_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_62_0 : PLift (cut 46 62 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_62_1 : PLift (cut 46 62 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_62_2 : PLift (rest 46 62 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_62 : Rows 46 62 63 := single (bind c_46_62_0.down (bind c_46_62_1.down c_46_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_73_0 : PLift (cut 46 73 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_73_1 : PLift (cut 46 73 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_73_2 : PLift (rest 46 73 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_73 : Rows 46 73 74 := single (bind c_46_73_0.down (bind c_46_73_1.down c_46_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_75_0 : PLift (cut 46 75 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_75_1 : PLift (cut 46 75 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_75_2 : PLift (cut 46 75 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_75_3 : PLift (cut 46 75 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_75_4 : PLift (cut 46 75 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_75_5 : PLift (cut 46 75 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_75_6 : PLift (rest 46 75 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_75 : Rows 46 75 76 := single (bind c_46_75_0.down (bind c_46_75_1.down (bind c_46_75_2.down (bind c_46_75_3.down (bind c_46_75_4.down (bind c_46_75_5.down c_46_75_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_95 : PLift (many 46 95 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_95 : Rows 46 95 97 := block c_46_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_11_0 : PLift (cut 47 11 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_11_1 : PLift (rest 47 11 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_11 : Rows 47 11 12 := single (bind c_47_11_0.down c_47_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_0 : PLift (cut 47 34 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_1 : PLift (cut 47 34 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_2 : PLift (cut 47 34 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_3 : PLift (cut 47 34 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_4 : PLift (cut 47 34 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_5 : PLift (cut 47 34 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_6 : PLift (cut 47 34 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_7 : PLift (cut 47 34 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_8 : PLift (cut 47 34 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_9 : PLift (cut 47 34 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_10 : PLift (cut 47 34 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_34_11 : PLift (rest 47 34 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_34 : Rows 47 34 35 := single (bind c_47_34_0.down (bind c_47_34_1.down (bind c_47_34_2.down (bind c_47_34_3.down (bind c_47_34_4.down (bind c_47_34_5.down (bind c_47_34_6.down (bind c_47_34_7.down (bind c_47_34_8.down (bind c_47_34_9.down (bind c_47_34_10.down c_47_34_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_45 : PLift (many 47 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_45 : Rows 47 45 47 := block c_47_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_54_0 : PLift (cut 47 54 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_54_1 : PLift (cut 47 54 8 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_54_2 : PLift (cut 47 54 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_54_3 : PLift (rest 47 54 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_54 : Rows 47 54 55 := single (bind c_47_54_0.down (bind c_47_54_1.down (bind c_47_54_2.down c_47_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_56_0 : PLift (cut 47 56 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_56_1 : PLift (rest 47 56 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_56 : Rows 47 56 57 := single (bind c_47_56_0.down c_47_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_65_0 : PLift (cut 47 65 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_65_1 : PLift (cut 47 65 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_65_2 : PLift (cut 47 65 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_65_3 : PLift (cut 47 65 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_65_4 : PLift (cut 47 65 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_65_5 : PLift (cut 47 65 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_65_6 : PLift (rest 47 65 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_65 : Rows 47 65 66 := single (bind c_47_65_0.down (bind c_47_65_1.down (bind c_47_65_2.down (bind c_47_65_3.down (bind c_47_65_4.down (bind c_47_65_5.down c_47_65_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_72_0 : PLift (cut 47 72 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_72_1 : PLift (cut 47 72 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_72_2 : PLift (cut 47 72 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_72_3 : PLift (cut 47 72 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_72_4 : PLift (cut 47 72 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_72_5 : PLift (rest 47 72 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_72 : Rows 47 72 73 := single (bind c_47_72_0.down (bind c_47_72_1.down (bind c_47_72_2.down (bind c_47_72_3.down (bind c_47_72_4.down c_47_72_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_81_0 : PLift (cut 47 81 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_81_1 : PLift (rest 47 81 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_81 : Rows 47 81 82 := single (bind c_47_81_0.down c_47_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_85 : PLift (many 47 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_85 : Rows 47 85 86 := block c_47_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_90 : PLift (many 47 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_90 : Rows 47 90 92 := block c_47_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_102_0 : PLift (cut 47 102 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_102_1 : PLift (cut 47 102 5 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_102_2 : PLift (rest 47 102 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_102 : Rows 47 102 103 := single (bind c_47_102_0.down (bind c_47_102_1.down c_47_102_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_112_0 : PLift (cut 47 112 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_112_1 : PLift (cut 47 112 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_112_2 : PLift (rest 47 112 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_112 : Rows 47 112 113 := single (bind c_47_112_0.down (bind c_47_112_1.down c_47_112_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_6_0 : PLift (cut 48 6 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_6_1 : PLift (cut 48 6 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_6_2 : PLift (cut 48 6 24 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_6_3 : PLift (rest 48 6 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_6 : Rows 48 6 7 := single (bind c_48_6_0.down (bind c_48_6_1.down (bind c_48_6_2.down c_48_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_11_0 : PLift (cut 48 11 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_11_1 : PLift (rest 48 11 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_11 : Rows 48 11 12 := single (bind c_48_11_0.down c_48_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_0 : PLift (cut 48 36 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_1 : PLift (cut 48 36 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_2 : PLift (cut 48 36 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_3 : PLift (cut 48 36 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_4 : PLift (cut 48 36 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_5 : PLift (cut 48 36 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_6 : PLift (cut 48 36 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_7 : PLift (cut 48 36 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_36_8 : PLift (rest 48 36 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_36 : Rows 48 36 37 := single (bind c_48_36_0.down (bind c_48_36_1.down (bind c_48_36_2.down (bind c_48_36_3.down (bind c_48_36_4.down (bind c_48_36_5.down (bind c_48_36_6.down (bind c_48_36_7.down c_48_36_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_51_0 : PLift (cut 48 51 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_51_1 : PLift (cut 48 51 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_51_2 : PLift (cut 48 51 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_51_3 : PLift (cut 48 51 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_51_4 : PLift (cut 48 51 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_51_5 : PLift (cut 48 51 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_51_6 : PLift (rest 48 51 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_51 : Rows 48 51 52 := single (bind c_48_51_0.down (bind c_48_51_1.down (bind c_48_51_2.down (bind c_48_51_3.down (bind c_48_51_4.down (bind c_48_51_5.down c_48_51_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_0 : PLift (cut 48 68 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_1 : PLift (cut 48 68 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_2 : PLift (cut 48 68 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_3 : PLift (cut 48 68 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_4 : PLift (cut 48 68 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_5 : PLift (cut 48 68 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_6 : PLift (cut 48 68 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_68_7 : PLift (rest 48 68 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_68 : Rows 48 68 69 := single (bind c_48_68_0.down (bind c_48_68_1.down (bind c_48_68_2.down (bind c_48_68_3.down (bind c_48_68_4.down (bind c_48_68_5.down (bind c_48_68_6.down c_48_68_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_76_0 : PLift (cut 48 76 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_76_1 : PLift (rest 48 76 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_76 : Rows 48 76 77 := single (bind c_48_76_0.down c_48_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_95_0 : PLift (cut 48 95 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_95_1 : PLift (rest 48 95 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_95 : Rows 48 95 96 := single (bind c_48_95_0.down c_48_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_97_0 : PLift (cut 48 97 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_97_1 : PLift (cut 48 97 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_97_2 : PLift (cut 48 97 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_97_3 : PLift (rest 48 97 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_97 : Rows 48 97 98 := single (bind c_48_97_0.down (bind c_48_97_1.down (bind c_48_97_2.down c_48_97_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_6 : PLift (many 49 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_6 : Rows 49 6 7 := block c_49_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_19_0 : PLift (cut 49 19 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_19_1 : PLift (cut 49 19 14 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_19_2 : PLift (cut 49 19 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_19_3 : PLift (cut 49 19 33 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_19_4 : PLift (rest 49 19 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_19 : Rows 49 19 20 := single (bind c_49_19_0.down (bind c_49_19_1.down (bind c_49_19_2.down (bind c_49_19_3.down c_49_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_24_0 : PLift (cut 49 24 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_24_1 : PLift (cut 49 24 32 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_24_2 : PLift (rest 49 24 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_24 : Rows 49 24 25 := single (bind c_49_24_0.down (bind c_49_24_1.down c_49_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_28_0 : PLift (cut 49 28 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_28_1 : PLift (cut 49 28 10 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_28_2 : PLift (cut 49 28 28 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_28_3 : PLift (rest 49 28 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_28 : Rows 49 28 29 := single (bind c_49_28_0.down (bind c_49_28_1.down (bind c_49_28_2.down c_49_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_45 : PLift (many 49 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_45 : Rows 49 45 47 := block c_49_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_54_0 : PLift (cut 49 54 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_54_1 : PLift (cut 49 54 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_54_2 : PLift (cut 49 54 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_54_3 : PLift (rest 49 54 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_54 : Rows 49 54 55 := single (bind c_49_54_0.down (bind c_49_54_1.down (bind c_49_54_2.down c_49_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_61_0 : PLift (cut 49 61 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_61_1 : PLift (cut 49 61 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_61_2 : PLift (rest 49 61 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_61 : Rows 49 61 62 := single (bind c_49_61_0.down (bind c_49_61_1.down c_49_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_64_0 : PLift (cut 49 64 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_64_1 : PLift (rest 49 64 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_64 : Rows 49 64 65 := single (bind c_49_64_0.down c_49_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_67_0 : PLift (cut 49 67 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_67_1 : PLift (rest 49 67 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_67 : Rows 49 67 68 := single (bind c_49_67_0.down c_49_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_85 : PLift (many 49 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_85 : Rows 49 85 86 := block c_49_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_29 : PLift (many 50 29 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_29 : Rows 50 29 31 := block c_50_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_34_0 : PLift (cut 50 34 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_34_1 : PLift (cut 50 34 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_34_2 : PLift (cut 50 34 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_34_3 : PLift (rest 50 34 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_34 : Rows 50 34 35 := single (bind c_50_34_0.down (bind c_50_34_1.down (bind c_50_34_2.down c_50_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_37 : PLift (many 50 37 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_37 : Rows 50 37 40 := block c_50_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_59_0 : PLift (cut 50 59 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_59_1 : PLift (rest 50 59 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_59 : Rows 50 59 60 := single (bind c_50_59_0.down c_50_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_61 : PLift (many 50 61 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_61 : Rows 50 61 64 := block c_50_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_74 : PLift (many 50 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_74 : Rows 50 74 75 := block c_50_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_13 : PLift (many 51 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_13 : Rows 51 13 14 := block c_51_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_27_0 : PLift (cut 51 27 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_27_1 : PLift (cut 51 27 30 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_27_2 : PLift (rest 51 27 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_27 : Rows 51 27 28 := single (bind c_51_27_0.down (bind c_51_27_1.down c_51_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_33_0 : PLift (cut 51 33 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_33_1 : PLift (cut 51 33 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_33_2 : PLift (cut 51 33 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_33_3 : PLift (cut 51 33 26 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_33_4 : PLift (cut 51 33 40 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_33_5 : PLift (rest 51 33 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_33 : Rows 51 33 34 := single (bind c_51_33_0.down (bind c_51_33_1.down (bind c_51_33_2.down (bind c_51_33_3.down (bind c_51_33_4.down c_51_33_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_48 : PLift (many 51 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_48 : Rows 51 48 49 := block c_51_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_55_0 : PLift (cut 51 55 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_55_1 : PLift (cut 51 55 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_55_2 : PLift (cut 51 55 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_55_3 : PLift (cut 51 55 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_55_4 : PLift (cut 51 55 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_55_5 : PLift (rest 51 55 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_55 : Rows 51 55 56 := single (bind c_51_55_0.down (bind c_51_55_1.down (bind c_51_55_2.down (bind c_51_55_3.down (bind c_51_55_4.down c_51_55_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_65_0 : PLift (cut 51 65 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_65_1 : PLift (rest 51 65 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_65 : Rows 51 65 66 := single (bind c_51_65_0.down c_51_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_88 : PLift (many 51 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_88 : Rows 51 88 89 := block c_51_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_99_0 : PLift (cut 51 99 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_99_1 : PLift (rest 51 99 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_99 : Rows 51 99 100 := single (bind c_51_99_0.down c_51_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_9_0 : PLift (cut 52 9 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_9_1 : PLift (cut 52 9 16 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_9_2 : PLift (rest 52 9 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_9 : Rows 52 9 10 := single (bind c_52_9_0.down (bind c_52_9_1.down c_52_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_12_0 : PLift (cut 52 12 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_12_1 : PLift (rest 52 12 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_12 : Rows 52 12 13 := single (bind c_52_12_0.down c_52_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_23_0 : PLift (cut 52 23 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_23_1 : PLift (cut 52 23 9 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_23_2 : PLift (rest 52 23 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_23 : Rows 52 23 24 := single (bind c_52_23_0.down (bind c_52_23_1.down c_52_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_34_0 : PLift (cut 52 34 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_34_1 : PLift (rest 52 34 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_34 : Rows 52 34 35 := single (bind c_52_34_0.down c_52_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_54_0 : PLift (cut 52 54 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_54_1 : PLift (rest 52 54 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_54 : Rows 52 54 55 := single (bind c_52_54_0.down c_52_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_71 : PLift (many 52 71 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_71 : Rows 52 71 72 := block c_52_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_98 : PLift (many 52 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_98 : Rows 52 98 99 := block c_52_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_107_0 : PLift (cut 52 107 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_107_1 : PLift (rest 52 107 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_107 : Rows 52 107 108 := single (bind c_52_107_0.down c_52_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_11_0 : PLift (cut 53 11 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_11_1 : PLift (rest 53 11 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_11 : Rows 53 11 12 := single (bind c_53_11_0.down c_53_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_28_0 : PLift (cut 53 28 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_28_1 : PLift (cut 53 28 18 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_28_2 : PLift (rest 53 28 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_28 : Rows 53 28 29 := single (bind c_53_28_0.down (bind c_53_28_1.down c_53_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_44 : PLift (many 53 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_44 : Rows 53 44 45 := block c_53_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_45_0 : PLift (cut 53 45 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_45_1 : PLift (rest 53 45 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_45 : Rows 53 45 46 := single (bind c_53_45_0.down c_53_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_46_0 : PLift (cut 53 46 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_46_1 : PLift (rest 53 46 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_46 : Rows 53 46 47 := single (bind c_53_46_0.down c_53_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_54 : PLift (many 53 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_54 : Rows 53 54 55 := block c_53_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_68 : PLift (many 53 68 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_68 : Rows 53 68 69 := block c_53_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_8_0 : PLift (cut 54 8 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_8_1 : PLift (cut 54 8 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_8_2 : PLift (cut 54 8 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_8_3 : PLift (rest 54 8 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_8 : Rows 54 8 9 := single (bind c_54_8_0.down (bind c_54_8_1.down (bind c_54_8_2.down c_54_8_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_9_0 : PLift (cut 54 9 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_9_1 : PLift (cut 54 9 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_9_2 : PLift (cut 54 9 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_9_3 : PLift (cut 54 9 21 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_9_4 : PLift (rest 54 9 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_9 : Rows 54 9 10 := single (bind c_54_9_0.down (bind c_54_9_1.down (bind c_54_9_2.down (bind c_54_9_3.down c_54_9_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_17_0 : PLift (cut 54 17 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_17_1 : PLift (cut 54 17 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_17_2 : PLift (cut 54 17 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_17_3 : PLift (rest 54 17 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_17 : Rows 54 17 18 := single (bind c_54_17_0.down (bind c_54_17_1.down (bind c_54_17_2.down c_54_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_21 : PLift (many 54 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_21 : Rows 54 21 22 := block c_54_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_38_0 : PLift (cut 54 38 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_38_1 : PLift (rest 54 38 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_38 : Rows 54 38 39 := single (bind c_54_38_0.down c_54_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_54 : PLift (many 54 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_54 : Rows 54 54 55 := block c_54_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_76 : PLift (many 54 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_76 : Rows 54 76 77 := block c_54_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_79 : PLift (many 54 79 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_79 : Rows 54 79 82 := block c_54_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_0 : PLift (cut 55 0 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_1 : PLift (cut 55 0 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_2 : PLift (cut 55 0 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_3 : PLift (cut 55 0 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_4 : PLift (cut 55 0 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_5 : PLift (cut 55 0 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_6 : PLift (cut 55 0 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_0_7 : PLift (rest 55 0 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_0 : Rows 55 0 1 := single (bind c_55_0_0.down (bind c_55_0_1.down (bind c_55_0_2.down (bind c_55_0_3.down (bind c_55_0_4.down (bind c_55_0_5.down (bind c_55_0_6.down c_55_0_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_0 : PLift (cut 55 21 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_1 : PLift (cut 55 21 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_2 : PLift (cut 55 21 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_3 : PLift (cut 55 21 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_4 : PLift (cut 55 21 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_5 : PLift (cut 55 21 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_6 : PLift (cut 55 21 33 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_7 : PLift (cut 55 21 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_8 : PLift (cut 55 21 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_9 : PLift (cut 55 21 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_10 : PLift (cut 55 21 42 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_21_11 : PLift (rest 55 21 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_21 : Rows 55 21 22 := single (bind c_55_21_0.down (bind c_55_21_1.down (bind c_55_21_2.down (bind c_55_21_3.down (bind c_55_21_4.down (bind c_55_21_5.down (bind c_55_21_6.down (bind c_55_21_7.down (bind c_55_21_8.down (bind c_55_21_9.down (bind c_55_21_10.down c_55_21_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_0 : PLift (cut 55 37 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_1 : PLift (cut 55 37 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_2 : PLift (cut 55 37 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_3 : PLift (cut 55 37 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_4 : PLift (cut 55 37 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_5 : PLift (cut 55 37 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_6 : PLift (cut 55 37 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_7 : PLift (cut 55 37 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_8 : PLift (cut 55 37 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_9 : PLift (cut 55 37 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_10 : PLift (cut 55 37 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_11 : PLift (cut 55 37 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_12 : PLift (cut 55 37 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_13 : PLift (cut 55 37 43 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_37_14 : PLift (rest 55 37 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_37 : Rows 55 37 38 := single (bind c_55_37_0.down (bind c_55_37_1.down (bind c_55_37_2.down (bind c_55_37_3.down (bind c_55_37_4.down (bind c_55_37_5.down (bind c_55_37_6.down (bind c_55_37_7.down (bind c_55_37_8.down (bind c_55_37_9.down (bind c_55_37_10.down (bind c_55_37_11.down (bind c_55_37_12.down (bind c_55_37_13.down c_55_37_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_38_0 : PLift (cut 55 38 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_38_1 : PLift (cut 55 38 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_38_2 : PLift (rest 55 38 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_38 : Rows 55 38 39 := single (bind c_55_38_0.down (bind c_55_38_1.down c_55_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_78_0 : PLift (cut 55 78 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_78_1 : PLift (cut 55 78 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_78_2 : PLift (cut 55 78 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_78_3 : PLift (cut 55 78 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_78_4 : PLift (cut 55 78 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_78_5 : PLift (rest 55 78 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_78 : Rows 55 78 79 := single (bind c_55_78_0.down (bind c_55_78_1.down (bind c_55_78_2.down (bind c_55_78_3.down (bind c_55_78_4.down c_55_78_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_99_0 : PLift (cut 55 99 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_99_1 : PLift (rest 55 99 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_99 : Rows 55 99 100 := single (bind c_55_99_0.down c_55_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_112_0 : PLift (cut 55 112 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_112_1 : PLift (cut 55 112 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_112_2 : PLift (rest 55 112 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_112 : Rows 55 112 113 := single (bind c_55_112_0.down (bind c_55_112_1.down c_55_112_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_0 : PLift (cut 56 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_1 : PLift (cut 56 13 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_2 : PLift (cut 56 13 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_3 : PLift (cut 56 13 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_4 : PLift (cut 56 13 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_5 : PLift (cut 56 13 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_6 : PLift (cut 56 13 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_7 : PLift (cut 56 13 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_13_8 : PLift (rest 56 13 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_13 : Rows 56 13 14 := single (bind c_56_13_0.down (bind c_56_13_1.down (bind c_56_13_2.down (bind c_56_13_3.down (bind c_56_13_4.down (bind c_56_13_5.down (bind c_56_13_6.down (bind c_56_13_7.down c_56_13_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_0 : PLift (cut 56 74 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_1 : PLift (cut 56 74 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_2 : PLift (cut 56 74 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_3 : PLift (cut 56 74 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_4 : PLift (cut 56 74 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_5 : PLift (cut 56 74 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_6 : PLift (cut 56 74 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_7 : PLift (cut 56 74 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_8 : PLift (cut 56 74 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_9 : PLift (cut 56 74 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_74_10 : PLift (rest 56 74 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_74 : Rows 56 74 75 := single (bind c_56_74_0.down (bind c_56_74_1.down (bind c_56_74_2.down (bind c_56_74_3.down (bind c_56_74_4.down (bind c_56_74_5.down (bind c_56_74_6.down (bind c_56_74_7.down (bind c_56_74_8.down (bind c_56_74_9.down c_56_74_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_85_0 : PLift (cut 56 85 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_85_1 : PLift (rest 56 85 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_85 : Rows 56 85 86 := single (bind c_56_85_0.down c_56_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_102_0 : PLift (cut 56 102 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_102_1 : PLift (cut 56 102 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_102_2 : PLift (cut 56 102 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_102_3 : PLift (cut 56 102 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_102_4 : PLift (rest 56 102 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_102 : Rows 56 102 103 := single (bind c_56_102_0.down (bind c_56_102_1.down (bind c_56_102_2.down (bind c_56_102_3.down c_56_102_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_114 : PLift (many 56 114 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_114 : Rows 56 114 152 := block c_56_114.down

end KThree.SupportBatch3
