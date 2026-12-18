import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_4_0 : PLift (cut 34 4 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_4_1 : PLift (rest 34 4 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_4 : Rows 34 4 5 := single (bind c_34_4_0.down c_34_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_53 : PLift (many 34 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_53 : Rows 34 53 54 := block c_34_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_69_0 : PLift (cut 34 69 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_69_1 : PLift (cut 34 69 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_69_2 : PLift (cut 34 69 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_69_3 : PLift (cut 34 69 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_69_4 : PLift (cut 34 69 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_69_5 : PLift (cut 34 69 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_69_6 : PLift (rest 34 69 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_69 : Rows 34 69 70 := single (bind c_34_69_0.down (bind c_34_69_1.down (bind c_34_69_2.down (bind c_34_69_3.down (bind c_34_69_4.down (bind c_34_69_5.down c_34_69_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_82 : PLift (many 34 82 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_82 : Rows 34 82 83 := block c_34_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_106_0 : PLift (cut 34 106 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_106_1 : PLift (cut 34 106 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_106_2 : PLift (rest 34 106 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_106 : Rows 34 106 107 := single (bind c_34_106_0.down (bind c_34_106_1.down c_34_106_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_3 : PLift (many 35 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_3 : Rows 35 3 4 := block c_35_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_8_0 : PLift (cut 35 8 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_8_1 : PLift (rest 35 8 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_8 : Rows 35 8 9 := single (bind c_35_8_0.down c_35_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_0 : PLift (cut 35 13 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_1 : PLift (cut 35 13 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_2 : PLift (cut 35 13 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_3 : PLift (cut 35 13 10 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_4 : PLift (cut 35 13 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_5 : PLift (cut 35 13 36 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_6 : PLift (cut 35 13 38 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_13_7 : PLift (rest 35 13 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_13 : Rows 35 13 14 := single (bind c_35_13_0.down (bind c_35_13_1.down (bind c_35_13_2.down (bind c_35_13_3.down (bind c_35_13_4.down (bind c_35_13_5.down (bind c_35_13_6.down c_35_13_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_25_0 : PLift (cut 35 25 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_25_1 : PLift (cut 35 25 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_25_2 : PLift (cut 35 25 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_25_3 : PLift (rest 35 25 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_25 : Rows 35 25 26 := single (bind c_35_25_0.down (bind c_35_25_1.down (bind c_35_25_2.down c_35_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_47_0 : PLift (cut 35 47 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_47_1 : PLift (rest 35 47 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_47 : Rows 35 47 48 := single (bind c_35_47_0.down c_35_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_95 : PLift (many 35 95 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_95 : Rows 35 95 97 := block c_35_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_97_0 : PLift (cut 35 97 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_97_1 : PLift (rest 35 97 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_97 : Rows 35 97 98 := single (bind c_35_97_0.down c_35_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_100 : PLift (many 35 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_100 : Rows 35 100 101 := block c_35_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_102 : PLift (many 35 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_102 : Rows 35 102 103 := block c_35_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_105 : PLift (many 35 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_105 : Rows 35 105 106 := block c_35_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_107 : PLift (many 35 107 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_107 : Rows 35 107 109 := block c_35_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_7_0 : PLift (cut 36 7 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_7_1 : PLift (cut 36 7 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_7_2 : PLift (cut 36 7 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_7_3 : PLift (cut 36 7 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_7_4 : PLift (cut 36 7 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_7_5 : PLift (rest 36 7 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_7 : Rows 36 7 8 := single (bind c_36_7_0.down (bind c_36_7_1.down (bind c_36_7_2.down (bind c_36_7_3.down (bind c_36_7_4.down c_36_7_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_8_0 : PLift (cut 36 8 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_8_1 : PLift (cut 36 8 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_8_2 : PLift (cut 36 8 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_8_3 : PLift (cut 36 8 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_8_4 : PLift (cut 36 8 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_8_5 : PLift (cut 36 8 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_8_6 : PLift (rest 36 8 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_8 : Rows 36 8 9 := single (bind c_36_8_0.down (bind c_36_8_1.down (bind c_36_8_2.down (bind c_36_8_3.down (bind c_36_8_4.down (bind c_36_8_5.down c_36_8_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_29_0 : PLift (cut 36 29 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_29_1 : PLift (cut 36 29 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_29_2 : PLift (cut 36 29 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_29_3 : PLift (cut 36 29 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_29_4 : PLift (rest 36 29 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_29 : Rows 36 29 30 := single (bind c_36_29_0.down (bind c_36_29_1.down (bind c_36_29_2.down (bind c_36_29_3.down c_36_29_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_31_0 : PLift (cut 36 31 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_31_1 : PLift (cut 36 31 18 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_31_2 : PLift (rest 36 31 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_31 : Rows 36 31 32 := single (bind c_36_31_0.down (bind c_36_31_1.down c_36_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_35_0 : PLift (cut 36 35 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_35_1 : PLift (cut 36 35 15 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_35_2 : PLift (rest 36 35 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_35 : Rows 36 35 36 := single (bind c_36_35_0.down (bind c_36_35_1.down c_36_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_51_0 : PLift (cut 36 51 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_51_1 : PLift (rest 36 51 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_51 : Rows 36 51 52 := single (bind c_36_51_0.down c_36_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_56_0 : PLift (cut 36 56 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_56_1 : PLift (cut 36 56 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_56_2 : PLift (cut 36 56 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_56_3 : PLift (cut 36 56 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_56_4 : PLift (cut 36 56 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_56_5 : PLift (rest 36 56 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_56 : Rows 36 56 57 := single (bind c_36_56_0.down (bind c_36_56_1.down (bind c_36_56_2.down (bind c_36_56_3.down (bind c_36_56_4.down c_36_56_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_61_0 : PLift (cut 36 61 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_61_1 : PLift (cut 36 61 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_61_2 : PLift (cut 36 61 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_61_3 : PLift (rest 36 61 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_61 : Rows 36 61 62 := single (bind c_36_61_0.down (bind c_36_61_1.down (bind c_36_61_2.down c_36_61_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_74_0 : PLift (cut 36 74 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_74_1 : PLift (cut 36 74 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_74_2 : PLift (cut 36 74 6 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_74_3 : PLift (rest 36 74 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_74 : Rows 36 74 75 := single (bind c_36_74_0.down (bind c_36_74_1.down (bind c_36_74_2.down c_36_74_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_80_0 : PLift (cut 36 80 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_80_1 : PLift (rest 36 80 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_80 : Rows 36 80 81 := single (bind c_36_80_0.down c_36_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_113 : PLift (many 36 113 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_113 : Rows 36 113 114 := block c_36_113.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_23_0 : PLift (cut 37 23 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_23_1 : PLift (cut 37 23 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_23_2 : PLift (cut 37 23 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_23_3 : PLift (cut 37 23 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_23_4 : PLift (cut 37 23 33 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_23_5 : PLift (rest 37 23 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_23 : Rows 37 23 24 := single (bind c_37_23_0.down (bind c_37_23_1.down (bind c_37_23_2.down (bind c_37_23_3.down (bind c_37_23_4.down c_37_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_65_0 : PLift (cut 37 65 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_65_1 : PLift (cut 37 65 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_65_2 : PLift (cut 37 65 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_65_3 : PLift (cut 37 65 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_65_4 : PLift (cut 37 65 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_65_5 : PLift (rest 37 65 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_65 : Rows 37 65 66 := single (bind c_37_65_0.down (bind c_37_65_1.down (bind c_37_65_2.down (bind c_37_65_3.down (bind c_37_65_4.down c_37_65_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_78_0 : PLift (cut 37 78 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_78_1 : PLift (cut 37 78 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_78_2 : PLift (rest 37 78 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_78 : Rows 37 78 79 := single (bind c_37_78_0.down (bind c_37_78_1.down c_37_78_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_98_0 : PLift (cut 37 98 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_98_1 : PLift (rest 37 98 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_98 : Rows 37 98 99 := single (bind c_37_98_0.down c_37_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_103_0 : PLift (cut 37 103 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_103_1 : PLift (rest 37 103 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_103 : Rows 37 103 104 := single (bind c_37_103_0.down c_37_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_104_0 : PLift (cut 37 104 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_104_1 : PLift (cut 37 104 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_104_2 : PLift (rest 37 104 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_104 : Rows 37 104 105 := single (bind c_37_104_0.down (bind c_37_104_1.down c_37_104_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_0_0 : PLift (cut 38 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_0_1 : PLift (cut 38 0 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_0_2 : PLift (cut 38 0 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_0_3 : PLift (cut 38 0 25 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_0_4 : PLift (rest 38 0 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_0 : Rows 38 0 1 := single (bind c_38_0_0.down (bind c_38_0_1.down (bind c_38_0_2.down (bind c_38_0_3.down c_38_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_4_0 : PLift (cut 38 4 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_4_1 : PLift (cut 38 4 3 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_4_2 : PLift (cut 38 4 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_4_3 : PLift (cut 38 4 20 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_4_4 : PLift (rest 38 4 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_4 : Rows 38 4 5 := single (bind c_38_4_0.down (bind c_38_4_1.down (bind c_38_4_2.down (bind c_38_4_3.down c_38_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_8 : PLift (many 38 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_8 : Rows 38 8 9 := block c_38_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_0 : PLift (cut 38 74 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_1 : PLift (cut 38 74 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_2 : PLift (cut 38 74 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_3 : PLift (cut 38 74 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_4 : PLift (cut 38 74 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_5 : PLift (cut 38 74 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_6 : PLift (cut 38 74 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_7 : PLift (cut 38 74 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_8 : PLift (cut 38 74 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_9 : PLift (cut 38 74 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_10 : PLift (cut 38 74 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_11 : PLift (cut 38 74 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_12 : PLift (cut 38 74 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_13 : PLift (cut 38 74 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_74_14 : PLift (rest 38 74 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_74 : Rows 38 74 75 := single (bind c_38_74_0.down (bind c_38_74_1.down (bind c_38_74_2.down (bind c_38_74_3.down (bind c_38_74_4.down (bind c_38_74_5.down (bind c_38_74_6.down (bind c_38_74_7.down (bind c_38_74_8.down (bind c_38_74_9.down (bind c_38_74_10.down (bind c_38_74_11.down (bind c_38_74_12.down (bind c_38_74_13.down c_38_74_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_96_0 : PLift (cut 38 96 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_96_1 : PLift (cut 38 96 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_96_2 : PLift (cut 38 96 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_96_3 : PLift (cut 38 96 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_96_4 : PLift (rest 38 96 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_96 : Rows 38 96 97 := single (bind c_38_96_0.down (bind c_38_96_1.down (bind c_38_96_2.down (bind c_38_96_3.down c_38_96_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_105 : PLift (many 38 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_105 : Rows 38 105 106 := block c_38_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_108_0 : PLift (cut 38 108 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_108_1 : PLift (rest 38 108 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_108 : Rows 38 108 109 := single (bind c_38_108_0.down c_38_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_3_0 : PLift (cut 39 3 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_3_1 : PLift (rest 39 3 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_3 : Rows 39 3 4 := single (bind c_39_3_0.down c_39_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_10_0 : PLift (cut 39 10 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_10_1 : PLift (cut 39 10 13 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_10_2 : PLift (rest 39 10 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_10 : Rows 39 10 11 := single (bind c_39_10_0.down (bind c_39_10_1.down c_39_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_25_0 : PLift (cut 39 25 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_25_1 : PLift (cut 39 25 22 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_25_2 : PLift (rest 39 25 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_25 : Rows 39 25 26 := single (bind c_39_25_0.down (bind c_39_25_1.down c_39_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_0 : PLift (cut 39 28 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_1 : PLift (cut 39 28 3 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_2 : PLift (cut 39 28 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_3 : PLift (cut 39 28 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_4 : PLift (cut 39 28 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_5 : PLift (cut 39 28 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_6 : PLift (cut 39 28 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_28_7 : PLift (rest 39 28 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_28 : Rows 39 28 29 := single (bind c_39_28_0.down (bind c_39_28_1.down (bind c_39_28_2.down (bind c_39_28_3.down (bind c_39_28_4.down (bind c_39_28_5.down (bind c_39_28_6.down c_39_28_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_37_0 : PLift (cut 39 37 0 47 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_37_1 : PLift (rest 39 37 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_37 : Rows 39 37 38 := single (bind c_39_37_0.down c_39_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_62_0 : PLift (cut 39 62 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_62_1 : PLift (cut 39 62 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_62_2 : PLift (cut 39 62 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_62_3 : PLift (rest 39 62 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_62 : Rows 39 62 63 := single (bind c_39_62_0.down (bind c_39_62_1.down (bind c_39_62_2.down c_39_62_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_63_0 : PLift (cut 39 63 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_63_1 : PLift (cut 39 63 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_63_2 : PLift (cut 39 63 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_63_3 : PLift (cut 39 63 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_63_4 : PLift (cut 39 63 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_63_5 : PLift (rest 39 63 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_63 : Rows 39 63 64 := single (bind c_39_63_0.down (bind c_39_63_1.down (bind c_39_63_2.down (bind c_39_63_3.down (bind c_39_63_4.down c_39_63_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_72_0 : PLift (cut 39 72 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_72_1 : PLift (cut 39 72 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_72_2 : PLift (cut 39 72 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_72_3 : PLift (cut 39 72 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_72_4 : PLift (rest 39 72 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_72 : Rows 39 72 73 := single (bind c_39_72_0.down (bind c_39_72_1.down (bind c_39_72_2.down (bind c_39_72_3.down c_39_72_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_78_0 : PLift (cut 39 78 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_78_1 : PLift (rest 39 78 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_78 : Rows 39 78 79 := single (bind c_39_78_0.down c_39_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_81_0 : PLift (cut 39 81 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_81_1 : PLift (rest 39 81 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_81 : Rows 39 81 82 := single (bind c_39_81_0.down c_39_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_16_0 : PLift (cut 40 16 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_16_1 : PLift (cut 40 16 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_16_2 : PLift (cut 40 16 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_16_3 : PLift (cut 40 16 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_16_4 : PLift (cut 40 16 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_16_5 : PLift (cut 40 16 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_16_6 : PLift (rest 40 16 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_16 : Rows 40 16 17 := single (bind c_40_16_0.down (bind c_40_16_1.down (bind c_40_16_2.down (bind c_40_16_3.down (bind c_40_16_4.down (bind c_40_16_5.down c_40_16_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_24_0 : PLift (cut 40 24 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_24_1 : PLift (cut 40 24 15 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_24_2 : PLift (cut 40 24 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_24_3 : PLift (rest 40 24 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_24 : Rows 40 24 25 := single (bind c_40_24_0.down (bind c_40_24_1.down (bind c_40_24_2.down c_40_24_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_40_0 : PLift (cut 40 40 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_40_1 : PLift (cut 40 40 29 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_40_2 : PLift (cut 40 40 38 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_40_3 : PLift (rest 40 40 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_40 : Rows 40 40 41 := single (bind c_40_40_0.down (bind c_40_40_1.down (bind c_40_40_2.down c_40_40_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_60_0 : PLift (cut 40 60 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_60_1 : PLift (cut 40 60 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_60_2 : PLift (cut 40 60 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_60_3 : PLift (cut 40 60 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_60_4 : PLift (rest 40 60 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_60 : Rows 40 60 61 := single (bind c_40_60_0.down (bind c_40_60_1.down (bind c_40_60_2.down (bind c_40_60_3.down c_40_60_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_19_0 : PLift (cut 41 19 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_19_1 : PLift (cut 41 19 21 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_19_2 : PLift (rest 41 19 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_19 : Rows 41 19 20 := single (bind c_41_19_0.down (bind c_41_19_1.down c_41_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_24_0 : PLift (cut 41 24 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_24_1 : PLift (cut 41 24 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_24_2 : PLift (cut 41 24 27 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_24_3 : PLift (cut 41 24 36 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_24_4 : PLift (rest 41 24 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_24 : Rows 41 24 25 := single (bind c_41_24_0.down (bind c_41_24_1.down (bind c_41_24_2.down (bind c_41_24_3.down c_41_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_26_0 : PLift (cut 41 26 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_26_1 : PLift (cut 41 26 27 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_26_2 : PLift (rest 41 26 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_26 : Rows 41 26 27 := single (bind c_41_26_0.down (bind c_41_26_1.down c_41_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_0 : PLift (cut 41 33 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_1 : PLift (cut 41 33 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_2 : PLift (cut 41 33 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_3 : PLift (cut 41 33 34 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_4 : PLift (cut 41 33 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_5 : PLift (cut 41 33 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_6 : PLift (cut 41 33 42 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_33_7 : PLift (rest 41 33 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_33 : Rows 41 33 34 := single (bind c_41_33_0.down (bind c_41_33_1.down (bind c_41_33_2.down (bind c_41_33_3.down (bind c_41_33_4.down (bind c_41_33_5.down (bind c_41_33_6.down c_41_33_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_37_0 : PLift (cut 41 37 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_37_1 : PLift (cut 41 37 22 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_37_2 : PLift (rest 41 37 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_37 : Rows 41 37 38 := single (bind c_41_37_0.down (bind c_41_37_1.down c_41_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_72_0 : PLift (cut 41 72 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_72_1 : PLift (cut 41 72 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_72_2 : PLift (cut 41 72 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_72_3 : PLift (rest 41 72 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_72 : Rows 41 72 73 := single (bind c_41_72_0.down (bind c_41_72_1.down (bind c_41_72_2.down c_41_72_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_85 : PLift (many 41 85 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_85 : Rows 41 85 87 := block c_41_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_97 : PLift (many 41 97 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_97 : Rows 41 97 100 := block c_41_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_101 : PLift (many 41 101 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_101 : Rows 41 101 104 := block c_41_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_10_0 : PLift (cut 42 10 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_10_1 : PLift (cut 42 10 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_10_2 : PLift (rest 42 10 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_10 : Rows 42 10 11 := single (bind c_42_10_0.down (bind c_42_10_1.down c_42_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_20_0 : PLift (cut 42 20 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_20_1 : PLift (cut 42 20 12 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_20_2 : PLift (cut 42 20 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_20_3 : PLift (cut 42 20 41 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_20_4 : PLift (rest 42 20 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_20 : Rows 42 20 21 := single (bind c_42_20_0.down (bind c_42_20_1.down (bind c_42_20_2.down (bind c_42_20_3.down c_42_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_24_0 : PLift (cut 42 24 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_24_1 : PLift (rest 42 24 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_24 : Rows 42 24 25 := single (bind c_42_24_0.down c_42_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_25_0 : PLift (cut 42 25 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_25_1 : PLift (rest 42 25 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_25 : Rows 42 25 26 := single (bind c_42_25_0.down c_42_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_33_0 : PLift (cut 42 33 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_33_1 : PLift (cut 42 33 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_33_2 : PLift (cut 42 33 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_33_3 : PLift (rest 42 33 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_33 : Rows 42 33 34 := single (bind c_42_33_0.down (bind c_42_33_1.down (bind c_42_33_2.down c_42_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_38_0 : PLift (cut 42 38 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_38_1 : PLift (cut 42 38 14 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_38_2 : PLift (cut 42 38 30 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_38_3 : PLift (rest 42 38 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_38 : Rows 42 38 39 := single (bind c_42_38_0.down (bind c_42_38_1.down (bind c_42_38_2.down c_42_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_58_0 : PLift (cut 42 58 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_58_1 : PLift (rest 42 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_58 : Rows 42 58 59 := single (bind c_42_58_0.down c_42_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_62_0 : PLift (cut 42 62 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_62_1 : PLift (rest 42 62 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_62 : Rows 42 62 63 := single (bind c_42_62_0.down c_42_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_97 : PLift (many 42 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_97 : Rows 42 97 98 := block c_42_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_46_0 : PLift (cut 43 46 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_46_1 : PLift (cut 43 46 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_46_2 : PLift (rest 43 46 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_46 : Rows 43 46 47 := single (bind c_43_46_0.down (bind c_43_46_1.down c_43_46_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_52 : PLift (many 43 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_52 : Rows 43 52 53 := block c_43_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_92 : PLift (many 43 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_92 : Rows 43 92 93 := block c_43_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_109 : PLift (many 43 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_109 : Rows 43 109 110 := block c_43_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_1_0 : PLift (cut 44 1 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_1_1 : PLift (rest 44 1 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_1 : Rows 44 1 2 := single (bind c_44_1_0.down c_44_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_2_0 : PLift (cut 44 2 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_2_1 : PLift (cut 44 2 10 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_2_2 : PLift (rest 44 2 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_2 : Rows 44 2 3 := single (bind c_44_2_0.down (bind c_44_2_1.down c_44_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_23_0 : PLift (cut 44 23 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_23_1 : PLift (cut 44 23 11 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_23_2 : PLift (rest 44 23 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_23 : Rows 44 23 24 := single (bind c_44_23_0.down (bind c_44_23_1.down c_44_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_29_0 : PLift (cut 44 29 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_29_1 : PLift (cut 44 29 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_29_2 : PLift (cut 44 29 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_29_3 : PLift (cut 44 29 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_29_4 : PLift (cut 44 29 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_29_5 : PLift (cut 44 29 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_29_6 : PLift (rest 44 29 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_29 : Rows 44 29 30 := single (bind c_44_29_0.down (bind c_44_29_1.down (bind c_44_29_2.down (bind c_44_29_3.down (bind c_44_29_4.down (bind c_44_29_5.down c_44_29_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_54_0 : PLift (cut 44 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_54_1 : PLift (rest 44 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_54 : Rows 44 54 55 := single (bind c_44_54_0.down c_44_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_60 : PLift (many 44 60 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_60 : Rows 44 60 64 := block c_44_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_65 : PLift (many 44 65 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_65 : Rows 44 65 67 := block c_44_65.down

end KThree.SupportBatch3
