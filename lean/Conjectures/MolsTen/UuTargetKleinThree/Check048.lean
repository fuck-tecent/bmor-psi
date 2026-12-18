import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_2 : PLift (many 45 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_2 : Rows 45 2 3 := block c_45_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_22_0 : PLift (cut 45 22 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_22_1 : PLift (cut 45 22 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_22_2 : PLift (cut 45 22 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_22_3 : PLift (cut 45 22 31 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_22_4 : PLift (rest 45 22 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_22 : Rows 45 22 23 := single (bind c_45_22_0.down (bind c_45_22_1.down (bind c_45_22_2.down (bind c_45_22_3.down c_45_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_35_0 : PLift (cut 45 35 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_35_1 : PLift (cut 45 35 8 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_35_2 : PLift (rest 45 35 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_35 : Rows 45 35 36 := single (bind c_45_35_0.down (bind c_45_35_1.down c_45_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_42 : PLift (many 45 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_42 : Rows 45 42 43 := block c_45_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_53_0 : PLift (cut 45 53 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_53_1 : PLift (cut 45 53 18 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_53_2 : PLift (rest 45 53 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_53 : Rows 45 53 54 := single (bind c_45_53_0.down (bind c_45_53_1.down c_45_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_58_0 : PLift (cut 45 58 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_58_1 : PLift (cut 45 58 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_58_2 : PLift (rest 45 58 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_58 : Rows 45 58 59 := single (bind c_45_58_0.down (bind c_45_58_1.down c_45_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_79 : PLift (many 45 79 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_79 : Rows 45 79 82 := block c_45_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_107_0 : PLift (cut 45 107 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_107_1 : PLift (rest 45 107 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_107 : Rows 45 107 108 := single (bind c_45_107_0.down c_45_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_1_0 : PLift (cut 46 1 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_1_1 : PLift (cut 46 1 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_1_2 : PLift (rest 46 1 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_1 : Rows 46 1 2 := single (bind c_46_1_0.down (bind c_46_1_1.down c_46_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_3_0 : PLift (cut 46 3 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_3_1 : PLift (rest 46 3 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_3 : Rows 46 3 4 := single (bind c_46_3_0.down c_46_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_9_0 : PLift (cut 46 9 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_9_1 : PLift (rest 46 9 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_9 : Rows 46 9 10 := single (bind c_46_9_0.down c_46_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_0 : PLift (cut 46 33 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_1 : PLift (cut 46 33 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_2 : PLift (cut 46 33 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_3 : PLift (cut 46 33 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_4 : PLift (cut 46 33 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_5 : PLift (cut 46 33 30 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_6 : PLift (cut 46 33 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_7 : PLift (cut 46 33 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_33_8 : PLift (rest 46 33 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_33 : Rows 46 33 34 := single (bind c_46_33_0.down (bind c_46_33_1.down (bind c_46_33_2.down (bind c_46_33_3.down (bind c_46_33_4.down (bind c_46_33_5.down (bind c_46_33_6.down (bind c_46_33_7.down c_46_33_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_56_0 : PLift (cut 46 56 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_56_1 : PLift (cut 46 56 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_56_2 : PLift (rest 46 56 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_56 : Rows 46 56 57 := single (bind c_46_56_0.down (bind c_46_56_1.down c_46_56_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_77 : PLift (many 46 77 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_77 : Rows 46 77 80 := block c_46_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_91_0 : PLift (cut 46 91 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_91_1 : PLift (rest 46 91 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_91 : Rows 46 91 92 := single (bind c_46_91_0.down c_46_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_94_0 : PLift (cut 46 94 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_94_1 : PLift (rest 46 94 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_94 : Rows 46 94 95 := single (bind c_46_94_0.down c_46_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_106 : PLift (many 46 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_106 : Rows 46 106 107 := block c_46_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_1_0 : PLift (cut 47 1 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_1_1 : PLift (cut 47 1 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_1_2 : PLift (cut 47 1 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_1_3 : PLift (cut 47 1 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_1_4 : PLift (cut 47 1 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_1_5 : PLift (rest 47 1 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_1 : Rows 47 1 2 := single (bind c_47_1_0.down (bind c_47_1_1.down (bind c_47_1_2.down (bind c_47_1_3.down (bind c_47_1_4.down c_47_1_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_12_0 : PLift (cut 47 12 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_12_1 : PLift (cut 47 12 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_12_2 : PLift (cut 47 12 20 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_12_3 : PLift (rest 47 12 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_12 : Rows 47 12 13 := single (bind c_47_12_0.down (bind c_47_12_1.down (bind c_47_12_2.down c_47_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_0 : PLift (cut 47 21 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_1 : PLift (cut 47 21 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_2 : PLift (cut 47 21 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_3 : PLift (cut 47 21 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_4 : PLift (cut 47 21 35 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_5 : PLift (cut 47 21 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_6 : PLift (cut 47 21 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_21_7 : PLift (rest 47 21 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_21 : Rows 47 21 22 := single (bind c_47_21_0.down (bind c_47_21_1.down (bind c_47_21_2.down (bind c_47_21_3.down (bind c_47_21_4.down (bind c_47_21_5.down (bind c_47_21_6.down c_47_21_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_47_0 : PLift (cut 47 47 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_47_1 : PLift (cut 47 47 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_47_2 : PLift (cut 47 47 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_47_3 : PLift (cut 47 47 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_47_4 : PLift (rest 47 47 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_47 : Rows 47 47 48 := single (bind c_47_47_0.down (bind c_47_47_1.down (bind c_47_47_2.down (bind c_47_47_3.down c_47_47_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_49 : PLift (many 47 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_49 : Rows 47 49 50 := block c_47_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_68_0 : PLift (cut 47 68 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_68_1 : PLift (rest 47 68 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_68 : Rows 47 68 69 := single (bind c_47_68_0.down c_47_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_69_0 : PLift (cut 47 69 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_69_1 : PLift (cut 47 69 8 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_69_2 : PLift (rest 47 69 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_69 : Rows 47 69 70 := single (bind c_47_69_0.down (bind c_47_69_1.down c_47_69_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_70 : PLift (many 47 70 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_70 : Rows 47 70 72 := block c_47_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_94_0 : PLift (cut 47 94 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_94_1 : PLift (cut 47 94 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_94_2 : PLift (cut 47 94 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_94_3 : PLift (cut 47 94 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_94_4 : PLift (rest 47 94 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_94 : Rows 47 94 95 := single (bind c_47_94_0.down (bind c_47_94_1.down (bind c_47_94_2.down (bind c_47_94_3.down c_47_94_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_107_0 : PLift (cut 47 107 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_107_1 : PLift (rest 47 107 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_107 : Rows 47 107 108 := single (bind c_47_107_0.down c_47_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_0 : PLift (cut 48 8 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_1 : PLift (cut 48 8 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_2 : PLift (cut 48 8 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_3 : PLift (cut 48 8 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_4 : PLift (cut 48 8 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_5 : PLift (cut 48 8 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_6 : PLift (cut 48 8 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_8_7 : PLift (rest 48 8 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_8 : Rows 48 8 9 := single (bind c_48_8_0.down (bind c_48_8_1.down (bind c_48_8_2.down (bind c_48_8_3.down (bind c_48_8_4.down (bind c_48_8_5.down (bind c_48_8_6.down c_48_8_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_12_0 : PLift (cut 48 12 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_12_1 : PLift (cut 48 12 16 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_12_2 : PLift (rest 48 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_12 : Rows 48 12 13 := single (bind c_48_12_0.down (bind c_48_12_1.down c_48_12_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_0 : PLift (cut 48 25 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_1 : PLift (cut 48 25 5 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_2 : PLift (cut 48 25 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_3 : PLift (cut 48 25 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_4 : PLift (cut 48 25 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_5 : PLift (cut 48 25 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_6 : PLift (cut 48 25 31 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_25_7 : PLift (rest 48 25 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_25 : Rows 48 25 26 := single (bind c_48_25_0.down (bind c_48_25_1.down (bind c_48_25_2.down (bind c_48_25_3.down (bind c_48_25_4.down (bind c_48_25_5.down (bind c_48_25_6.down c_48_25_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_0 : PLift (cut 48 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_1 : PLift (cut 48 26 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_2 : PLift (cut 48 26 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_3 : PLift (cut 48 26 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_4 : PLift (cut 48 26 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_5 : PLift (cut 48 26 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_6 : PLift (cut 48 26 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_7 : PLift (cut 48 26 35 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_8 : PLift (cut 48 26 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_26_9 : PLift (rest 48 26 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_26 : Rows 48 26 27 := single (bind c_48_26_0.down (bind c_48_26_1.down (bind c_48_26_2.down (bind c_48_26_3.down (bind c_48_26_4.down (bind c_48_26_5.down (bind c_48_26_6.down (bind c_48_26_7.down (bind c_48_26_8.down c_48_26_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_58_0 : PLift (cut 48 58 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_58_1 : PLift (cut 48 58 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_58_2 : PLift (cut 48 58 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_58_3 : PLift (rest 48 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_58 : Rows 48 58 59 := single (bind c_48_58_0.down (bind c_48_58_1.down (bind c_48_58_2.down c_48_58_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_62_0 : PLift (cut 48 62 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_62_1 : PLift (rest 48 62 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_62 : Rows 48 62 63 := single (bind c_48_62_0.down c_48_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_82 : PLift (many 48 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_82 : Rows 48 82 84 := block c_48_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_5_0 : PLift (cut 49 5 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_5_1 : PLift (rest 49 5 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_5 : Rows 49 5 6 := single (bind c_49_5_0.down c_49_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_10_0 : PLift (cut 49 10 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_10_1 : PLift (cut 49 10 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_10_2 : PLift (cut 49 10 22 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_10_3 : PLift (rest 49 10 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_10 : Rows 49 10 11 := single (bind c_49_10_0.down (bind c_49_10_1.down (bind c_49_10_2.down c_49_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_16_0 : PLift (cut 49 16 0 48 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_16_1 : PLift (rest 49 16 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_16 : Rows 49 16 17 := single (bind c_49_16_0.down c_49_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_37_0 : PLift (cut 49 37 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_37_1 : PLift (rest 49 37 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_37 : Rows 49 37 38 := single (bind c_49_37_0.down c_49_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_41_0 : PLift (cut 49 41 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_41_1 : PLift (rest 49 41 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_41 : Rows 49 41 42 := single (bind c_49_41_0.down c_49_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_60_0 : PLift (cut 49 60 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_60_1 : PLift (rest 49 60 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_60 : Rows 49 60 61 := single (bind c_49_60_0.down c_49_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_71_0 : PLift (cut 49 71 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_71_1 : PLift (cut 49 71 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_71_2 : PLift (cut 49 71 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_71_3 : PLift (rest 49 71 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_71 : Rows 49 71 72 := single (bind c_49_71_0.down (bind c_49_71_1.down (bind c_49_71_2.down c_49_71_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_72_0 : PLift (cut 49 72 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_72_1 : PLift (cut 49 72 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_72_2 : PLift (cut 49 72 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_72_3 : PLift (cut 49 72 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_72_4 : PLift (cut 49 72 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_72_5 : PLift (rest 49 72 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_72 : Rows 49 72 73 := single (bind c_49_72_0.down (bind c_49_72_1.down (bind c_49_72_2.down (bind c_49_72_3.down (bind c_49_72_4.down c_49_72_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_76 : PLift (many 49 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_76 : Rows 49 76 77 := block c_49_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_94 : PLift (many 49 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_94 : Rows 49 94 95 := block c_49_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_104 : PLift (many 49 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_104 : Rows 49 104 105 := block c_49_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_3_0 : PLift (cut 50 3 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_3_1 : PLift (rest 50 3 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_3 : Rows 50 3 4 := single (bind c_50_3_0.down c_50_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_6_0 : PLift (cut 50 6 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_6_1 : PLift (rest 50 6 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_6 : Rows 50 6 7 := single (bind c_50_6_0.down c_50_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_24_0 : PLift (cut 50 24 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_24_1 : PLift (cut 50 24 13 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_24_2 : PLift (rest 50 24 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_24 : Rows 50 24 25 := single (bind c_50_24_0.down (bind c_50_24_1.down c_50_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_36_0 : PLift (cut 50 36 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_36_1 : PLift (cut 50 36 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_36_2 : PLift (rest 50 36 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_36 : Rows 50 36 37 := single (bind c_50_36_0.down (bind c_50_36_1.down c_50_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_12_0 : PLift (cut 51 12 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_12_1 : PLift (cut 51 12 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_12_2 : PLift (rest 51 12 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_12 : Rows 51 12 13 := single (bind c_51_12_0.down (bind c_51_12_1.down c_51_12_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_24_0 : PLift (cut 51 24 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_24_1 : PLift (rest 51 24 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_24 : Rows 51 24 25 := single (bind c_51_24_0.down c_51_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_73_0 : PLift (cut 51 73 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_73_1 : PLift (cut 51 73 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_73_2 : PLift (cut 51 73 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_73_3 : PLift (rest 51 73 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_73 : Rows 51 73 74 := single (bind c_51_73_0.down (bind c_51_73_1.down (bind c_51_73_2.down c_51_73_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_112 : PLift (many 51 112 40 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_112 : Rows 51 112 152 := block c_51_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_3_0 : PLift (cut 52 3 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_3_1 : PLift (cut 52 3 6 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_3_2 : PLift (rest 52 3 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_3 : Rows 52 3 4 := single (bind c_52_3_0.down (bind c_52_3_1.down c_52_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_22_0 : PLift (cut 52 22 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_22_1 : PLift (cut 52 22 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_22_2 : PLift (cut 52 22 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_22_3 : PLift (cut 52 22 29 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_22_4 : PLift (cut 52 22 42 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_22_5 : PLift (rest 52 22 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_22 : Rows 52 22 23 := single (bind c_52_22_0.down (bind c_52_22_1.down (bind c_52_22_2.down (bind c_52_22_3.down (bind c_52_22_4.down c_52_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_39_0 : PLift (cut 52 39 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_39_1 : PLift (cut 52 39 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_39_2 : PLift (rest 52 39 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_39 : Rows 52 39 40 := single (bind c_52_39_0.down (bind c_52_39_1.down c_52_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_43 : PLift (many 52 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_43 : Rows 52 43 44 := block c_52_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_57_0 : PLift (cut 52 57 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_57_1 : PLift (cut 52 57 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_57_2 : PLift (cut 52 57 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_57_3 : PLift (cut 52 57 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_57_4 : PLift (cut 52 57 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_57_5 : PLift (rest 52 57 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_57 : Rows 52 57 58 := single (bind c_52_57_0.down (bind c_52_57_1.down (bind c_52_57_2.down (bind c_52_57_3.down (bind c_52_57_4.down c_52_57_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_66_0 : PLift (cut 52 66 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_66_1 : PLift (rest 52 66 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_66 : Rows 52 66 67 := single (bind c_52_66_0.down c_52_66_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_4_0 : PLift (cut 53 4 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_4_1 : PLift (cut 53 4 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_4_2 : PLift (cut 53 4 26 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_4_3 : PLift (rest 53 4 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_4 : Rows 53 4 5 := single (bind c_53_4_0.down (bind c_53_4_1.down (bind c_53_4_2.down c_53_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_8_0 : PLift (cut 53 8 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_8_1 : PLift (cut 53 8 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_8_2 : PLift (cut 53 8 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_8_3 : PLift (cut 53 8 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_8_4 : PLift (rest 53 8 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_8 : Rows 53 8 9 := single (bind c_53_8_0.down (bind c_53_8_1.down (bind c_53_8_2.down (bind c_53_8_3.down c_53_8_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_29_0 : PLift (cut 53 29 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_29_1 : PLift (cut 53 29 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_29_2 : PLift (cut 53 29 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_29_3 : PLift (cut 53 29 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_29_4 : PLift (cut 53 29 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_29_5 : PLift (rest 53 29 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_29 : Rows 53 29 30 := single (bind c_53_29_0.down (bind c_53_29_1.down (bind c_53_29_2.down (bind c_53_29_3.down (bind c_53_29_4.down c_53_29_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_32_0 : PLift (cut 53 32 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_32_1 : PLift (cut 53 32 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_32_2 : PLift (cut 53 32 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_32_3 : PLift (rest 53 32 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_32 : Rows 53 32 33 := single (bind c_53_32_0.down (bind c_53_32_1.down (bind c_53_32_2.down c_53_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_55 : PLift (many 53 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_55 : Rows 53 55 56 := block c_53_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_56_0 : PLift (cut 53 56 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_56_1 : PLift (rest 53 56 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_56 : Rows 53 56 57 := single (bind c_53_56_0.down c_53_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_69 : PLift (many 53 69 7 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_69 : Rows 53 69 76 := block c_53_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_15_0 : PLift (cut 54 15 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_15_1 : PLift (cut 54 15 13 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_15_2 : PLift (rest 54 15 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_15 : Rows 54 15 16 := single (bind c_54_15_0.down (bind c_54_15_1.down c_54_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_28_0 : PLift (cut 54 28 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_28_1 : PLift (rest 54 28 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_28 : Rows 54 28 29 := single (bind c_54_28_0.down c_54_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_43_0 : PLift (cut 54 43 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_43_1 : PLift (cut 54 43 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_43_2 : PLift (cut 54 43 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_43_3 : PLift (rest 54 43 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_43 : Rows 54 43 44 := single (bind c_54_43_0.down (bind c_54_43_1.down (bind c_54_43_2.down c_54_43_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_74 : PLift (many 54 74 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_74 : Rows 54 74 76 := block c_54_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_85 : PLift (many 54 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_85 : Rows 54 85 86 := block c_54_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_102 : PLift (many 54 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_102 : Rows 54 102 103 := block c_54_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_106 : PLift (many 54 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_106 : Rows 54 106 107 := block c_54_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_4_0 : PLift (cut 55 4 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_4_1 : PLift (cut 55 4 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_4_2 : PLift (cut 55 4 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_4_3 : PLift (cut 55 4 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_4_4 : PLift (cut 55 4 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_4_5 : PLift (cut 55 4 34 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_4_6 : PLift (rest 55 4 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_4 : Rows 55 4 5 := single (bind c_55_4_0.down (bind c_55_4_1.down (bind c_55_4_2.down (bind c_55_4_3.down (bind c_55_4_4.down (bind c_55_4_5.down c_55_4_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_17_0 : PLift (cut 55 17 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_17_1 : PLift (cut 55 17 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_17_2 : PLift (cut 55 17 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_17_3 : PLift (cut 55 17 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_17_4 : PLift (cut 55 17 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_17_5 : PLift (cut 55 17 40 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_17_6 : PLift (rest 55 17 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_17 : Rows 55 17 18 := single (bind c_55_17_0.down (bind c_55_17_1.down (bind c_55_17_2.down (bind c_55_17_3.down (bind c_55_17_4.down (bind c_55_17_5.down c_55_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_20_0 : PLift (cut 55 20 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_20_1 : PLift (cut 55 20 6 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_20_2 : PLift (cut 55 20 26 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_20_3 : PLift (cut 55 20 37 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_20_4 : PLift (rest 55 20 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_20 : Rows 55 20 21 := single (bind c_55_20_0.down (bind c_55_20_1.down (bind c_55_20_2.down (bind c_55_20_3.down c_55_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_58_0 : PLift (cut 55 58 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_58_1 : PLift (cut 55 58 3 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_58_2 : PLift (cut 55 58 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_58_3 : PLift (cut 55 58 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_58_4 : PLift (cut 55 58 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_58_5 : PLift (cut 55 58 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_58_6 : PLift (rest 55 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_58 : Rows 55 58 59 := single (bind c_55_58_0.down (bind c_55_58_1.down (bind c_55_58_2.down (bind c_55_58_3.down (bind c_55_58_4.down (bind c_55_58_5.down c_55_58_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_61_0 : PLift (cut 55 61 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_61_1 : PLift (rest 55 61 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_61 : Rows 55 61 62 := single (bind c_55_61_0.down c_55_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_66_0 : PLift (cut 55 66 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_66_1 : PLift (cut 55 66 3 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_66_2 : PLift (cut 55 66 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_66_3 : PLift (rest 55 66 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_66 : Rows 55 66 67 := single (bind c_55_66_0.down (bind c_55_66_1.down (bind c_55_66_2.down c_55_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_88_0 : PLift (cut 55 88 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_88_1 : PLift (cut 55 88 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_88_2 : PLift (cut 55 88 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_88_3 : PLift (rest 55 88 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_88 : Rows 55 88 89 := single (bind c_55_88_0.down (bind c_55_88_1.down (bind c_55_88_2.down c_55_88_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_114 : PLift (many 55 114 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_114 : Rows 55 114 152 := block c_55_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_1 : PLift (many 56 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_1 : Rows 56 1 2 := block c_56_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_0 : PLift (cut 56 14 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_1 : PLift (cut 56 14 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_2 : PLift (cut 56 14 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_3 : PLift (cut 56 14 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_4 : PLift (cut 56 14 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_5 : PLift (cut 56 14 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_6 : PLift (cut 56 14 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_7 : PLift (cut 56 14 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_8 : PLift (cut 56 14 33 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_9 : PLift (cut 56 14 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_14_10 : PLift (rest 56 14 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_14 : Rows 56 14 15 := single (bind c_56_14_0.down (bind c_56_14_1.down (bind c_56_14_2.down (bind c_56_14_3.down (bind c_56_14_4.down (bind c_56_14_5.down (bind c_56_14_6.down (bind c_56_14_7.down (bind c_56_14_8.down (bind c_56_14_9.down c_56_14_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_30_0 : PLift (cut 56 30 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_30_1 : PLift (cut 56 30 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_30_2 : PLift (cut 56 30 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_30_3 : PLift (cut 56 30 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_30_4 : PLift (cut 56 30 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_30_5 : PLift (cut 56 30 30 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_30_6 : PLift (rest 56 30 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_30 : Rows 56 30 31 := single (bind c_56_30_0.down (bind c_56_30_1.down (bind c_56_30_2.down (bind c_56_30_3.down (bind c_56_30_4.down (bind c_56_30_5.down c_56_30_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_0 : PLift (cut 56 33 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_1 : PLift (cut 56 33 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_2 : PLift (cut 56 33 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_3 : PLift (cut 56 33 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_4 : PLift (cut 56 33 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_5 : PLift (cut 56 33 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_6 : PLift (cut 56 33 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_7 : PLift (cut 56 33 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_8 : PLift (cut 56 33 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_9 : PLift (cut 56 33 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_10 : PLift (cut 56 33 42 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_11 : PLift (cut 56 33 45 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_12 : PLift (cut 56 33 47 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_33_13 : PLift (rest 56 33 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_33 : Rows 56 33 34 := single (bind c_56_33_0.down (bind c_56_33_1.down (bind c_56_33_2.down (bind c_56_33_3.down (bind c_56_33_4.down (bind c_56_33_5.down (bind c_56_33_6.down (bind c_56_33_7.down (bind c_56_33_8.down (bind c_56_33_9.down (bind c_56_33_10.down (bind c_56_33_11.down (bind c_56_33_12.down c_56_33_13.down)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_0 : PLift (cut 56 36 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_1 : PLift (cut 56 36 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_2 : PLift (cut 56 36 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_3 : PLift (cut 56 36 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_4 : PLift (cut 56 36 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_5 : PLift (cut 56 36 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_6 : PLift (cut 56 36 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_7 : PLift (cut 56 36 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_8 : PLift (cut 56 36 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_9 : PLift (cut 56 36 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_10 : PLift (cut 56 36 33 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_36_11 : PLift (rest 56 36 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_36 : Rows 56 36 37 := single (bind c_56_36_0.down (bind c_56_36_1.down (bind c_56_36_2.down (bind c_56_36_3.down (bind c_56_36_4.down (bind c_56_36_5.down (bind c_56_36_6.down (bind c_56_36_7.down (bind c_56_36_8.down (bind c_56_36_9.down (bind c_56_36_10.down c_56_36_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_56_0 : PLift (cut 56 56 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_56_1 : PLift (rest 56 56 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_56 : Rows 56 56 57 := single (bind c_56_56_0.down c_56_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_63 : PLift (many 56 63 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_63 : Rows 56 63 65 := block c_56_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_69_0 : PLift (cut 56 69 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_69_1 : PLift (rest 56 69 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_69 : Rows 56 69 70 := single (bind c_56_69_0.down c_56_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_90_0 : PLift (cut 56 90 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_90_1 : PLift (rest 56 90 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_90 : Rows 56 90 91 := single (bind c_56_90_0.down c_56_90_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_94 : PLift (many 56 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_94 : Rows 56 94 95 := block c_56_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_99 : PLift (many 56 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_99 : Rows 56 99 100 := block c_56_99.down

end KThree.SupportBatch3
