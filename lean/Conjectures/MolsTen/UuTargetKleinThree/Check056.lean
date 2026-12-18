import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_35_0 : PLift (cut 57 35 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_35_1 : PLift (cut 57 35 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_35_2 : PLift (cut 57 35 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_35_3 : PLift (cut 57 35 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_35_4 : PLift (rest 57 35 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_35 : Rows 57 35 36 := single (bind c_57_35_0.down (bind c_57_35_1.down (bind c_57_35_2.down (bind c_57_35_3.down c_57_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_37 : PLift (many 57 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_37 : Rows 57 37 38 := block c_57_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_59_0 : PLift (cut 57 59 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_59_1 : PLift (cut 57 59 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_59_2 : PLift (cut 57 59 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_59_3 : PLift (rest 57 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_59 : Rows 57 59 60 := single (bind c_57_59_0.down (bind c_57_59_1.down (bind c_57_59_2.down c_57_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_61_0 : PLift (cut 57 61 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_61_1 : PLift (cut 57 61 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_61_2 : PLift (cut 57 61 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_61_3 : PLift (cut 57 61 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_61_4 : PLift (rest 57 61 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_61 : Rows 57 61 62 := single (bind c_57_61_0.down (bind c_57_61_1.down (bind c_57_61_2.down (bind c_57_61_3.down c_57_61_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_74_0 : PLift (cut 57 74 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_74_1 : PLift (cut 57 74 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_74_2 : PLift (cut 57 74 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_74_3 : PLift (cut 57 74 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_74_4 : PLift (cut 57 74 19 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_74_5 : PLift (rest 57 74 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_74 : Rows 57 74 75 := single (bind c_57_74_0.down (bind c_57_74_1.down (bind c_57_74_2.down (bind c_57_74_3.down (bind c_57_74_4.down c_57_74_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_83 : PLift (many 57 83 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_83 : Rows 57 83 87 := block c_57_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_89 : PLift (many 57 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_89 : Rows 57 89 90 := block c_57_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_100 : PLift (many 57 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_100 : Rows 57 100 101 := block c_57_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_104 : PLift (many 57 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_104 : Rows 57 104 105 := block c_57_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_105_0 : PLift (cut 57 105 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_105_1 : PLift (cut 57 105 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_105_2 : PLift (rest 57 105 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_105 : Rows 57 105 106 := single (bind c_57_105_0.down (bind c_57_105_1.down c_57_105_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_0_0 : PLift (cut 58 0 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_0_1 : PLift (cut 58 0 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_0_2 : PLift (cut 58 0 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_0_3 : PLift (cut 58 0 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_0_4 : PLift (rest 58 0 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_0 : Rows 58 0 1 := single (bind c_58_0_0.down (bind c_58_0_1.down (bind c_58_0_2.down (bind c_58_0_3.down c_58_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_1_0 : PLift (cut 58 1 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_1_1 : PLift (cut 58 1 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_1_2 : PLift (rest 58 1 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_1 : Rows 58 1 2 := single (bind c_58_1_0.down (bind c_58_1_1.down c_58_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_4_0 : PLift (cut 58 4 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_4_1 : PLift (rest 58 4 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_4 : Rows 58 4 5 := single (bind c_58_4_0.down c_58_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_29_0 : PLift (cut 58 29 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_29_1 : PLift (cut 58 29 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_29_2 : PLift (cut 58 29 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_29_3 : PLift (cut 58 29 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_29_4 : PLift (cut 58 29 31 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_29_5 : PLift (cut 58 29 41 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_29_6 : PLift (rest 58 29 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_29 : Rows 58 29 30 := single (bind c_58_29_0.down (bind c_58_29_1.down (bind c_58_29_2.down (bind c_58_29_3.down (bind c_58_29_4.down (bind c_58_29_5.down c_58_29_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_53_0 : PLift (cut 58 53 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_53_1 : PLift (cut 58 53 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_53_2 : PLift (rest 58 53 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_53 : Rows 58 53 54 := single (bind c_58_53_0.down (bind c_58_53_1.down c_58_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_96 : PLift (many 58 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_96 : Rows 58 96 98 := block c_58_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_108_0 : PLift (cut 58 108 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_108_1 : PLift (cut 58 108 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_108_2 : PLift (rest 58 108 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_108 : Rows 58 108 109 := single (bind c_58_108_0.down (bind c_58_108_1.down c_58_108_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_26_0 : PLift (cut 59 26 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_26_1 : PLift (cut 59 26 15 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_26_2 : PLift (rest 59 26 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_26 : Rows 59 26 27 := single (bind c_59_26_0.down (bind c_59_26_1.down c_59_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_36_0 : PLift (cut 59 36 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_36_1 : PLift (rest 59 36 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_36 : Rows 59 36 37 := single (bind c_59_36_0.down c_59_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_65 : PLift (many 59 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_65 : Rows 59 65 66 := block c_59_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_74_0 : PLift (cut 59 74 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_74_1 : PLift (cut 59 74 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_74_2 : PLift (rest 59 74 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_74 : Rows 59 74 75 := single (bind c_59_74_0.down (bind c_59_74_1.down c_59_74_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_7 : PLift (many 60 7 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_7 : Rows 60 7 9 := block c_60_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_27_0 : PLift (cut 60 27 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_27_1 : PLift (cut 60 27 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_27_2 : PLift (cut 60 27 18 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_27_3 : PLift (rest 60 27 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_27 : Rows 60 27 28 := single (bind c_60_27_0.down (bind c_60_27_1.down (bind c_60_27_2.down c_60_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_41 : PLift (many 60 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_41 : Rows 60 41 42 := block c_60_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_47_0 : PLift (cut 60 47 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_47_1 : PLift (rest 60 47 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_47 : Rows 60 47 48 := single (bind c_60_47_0.down c_60_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_57_0 : PLift (cut 60 57 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_57_1 : PLift (cut 60 57 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_57_2 : PLift (rest 60 57 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_57 : Rows 60 57 58 := single (bind c_60_57_0.down (bind c_60_57_1.down c_60_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_71_0 : PLift (cut 60 71 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_71_1 : PLift (cut 60 71 14 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_71_2 : PLift (rest 60 71 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_71 : Rows 60 71 72 := single (bind c_60_71_0.down (bind c_60_71_1.down c_60_71_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_84 : PLift (many 60 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_84 : Rows 60 84 85 := block c_60_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_102 : PLift (many 60 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_102 : Rows 60 102 103 := block c_60_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_0 : PLift (many 61 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_0 : Rows 61 0 1 := block c_61_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_66_0 : PLift (cut 61 66 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_66_1 : PLift (cut 61 66 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_66_2 : PLift (cut 61 66 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_66_3 : PLift (rest 61 66 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_66 : Rows 61 66 67 := single (bind c_61_66_0.down (bind c_61_66_1.down (bind c_61_66_2.down c_61_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_99_0 : PLift (cut 61 99 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_99_1 : PLift (rest 61 99 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_99 : Rows 61 99 100 := single (bind c_61_99_0.down c_61_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_109 : PLift (many 61 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_109 : Rows 61 109 110 := block c_61_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_7_0 : PLift (cut 62 7 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_7_1 : PLift (cut 62 7 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_7_2 : PLift (rest 62 7 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_7 : Rows 62 7 8 := single (bind c_62_7_0.down (bind c_62_7_1.down c_62_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_10_0 : PLift (cut 62 10 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_10_1 : PLift (cut 62 10 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_10_2 : PLift (rest 62 10 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_10 : Rows 62 10 11 := single (bind c_62_10_0.down (bind c_62_10_1.down c_62_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_14_0 : PLift (cut 62 14 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_14_1 : PLift (cut 62 14 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_14_2 : PLift (cut 62 14 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_14_3 : PLift (rest 62 14 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_14 : Rows 62 14 15 := single (bind c_62_14_0.down (bind c_62_14_1.down (bind c_62_14_2.down c_62_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_20 : PLift (many 62 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_20 : Rows 62 20 21 := block c_62_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_33_0 : PLift (cut 62 33 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_33_1 : PLift (cut 62 33 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_33_2 : PLift (cut 62 33 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_33_3 : PLift (cut 62 33 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_33_4 : PLift (cut 62 33 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_33_5 : PLift (rest 62 33 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_33 : Rows 62 33 34 := single (bind c_62_33_0.down (bind c_62_33_1.down (bind c_62_33_2.down (bind c_62_33_3.down (bind c_62_33_4.down c_62_33_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_54_0 : PLift (cut 62 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_54_1 : PLift (rest 62 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_54 : Rows 62 54 55 := single (bind c_62_54_0.down c_62_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_1_0 : PLift (cut 63 1 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_1_1 : PLift (rest 63 1 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_1 : Rows 63 1 2 := single (bind c_63_1_0.down c_63_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_2_0 : PLift (cut 63 2 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_2_1 : PLift (rest 63 2 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_2 : Rows 63 2 3 := single (bind c_63_2_0.down c_63_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_37_0 : PLift (cut 63 37 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_37_1 : PLift (rest 63 37 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_37 : Rows 63 37 38 := single (bind c_63_37_0.down c_63_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_46 : PLift (many 63 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_46 : Rows 63 46 47 := block c_63_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_47_0 : PLift (cut 63 47 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_47_1 : PLift (rest 63 47 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_47 : Rows 63 47 48 := single (bind c_63_47_0.down c_63_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_52 : PLift (many 63 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_52 : Rows 63 52 53 := block c_63_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_53_0 : PLift (cut 63 53 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_53_1 : PLift (rest 63 53 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_53 : Rows 63 53 54 := single (bind c_63_53_0.down c_63_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_54_0 : PLift (cut 63 54 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_54_1 : PLift (cut 63 54 14 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_54_2 : PLift (rest 63 54 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_54 : Rows 63 54 55 := single (bind c_63_54_0.down (bind c_63_54_1.down c_63_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_65_0 : PLift (cut 63 65 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_65_1 : PLift (cut 63 65 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_65_2 : PLift (cut 63 65 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_65_3 : PLift (cut 63 65 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_65_4 : PLift (rest 63 65 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_65 : Rows 63 65 66 := single (bind c_63_65_0.down (bind c_63_65_1.down (bind c_63_65_2.down (bind c_63_65_3.down c_63_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_6_0 : PLift (cut 64 6 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_6_1 : PLift (cut 64 6 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_6_2 : PLift (rest 64 6 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_6 : Rows 64 6 7 := single (bind c_64_6_0.down (bind c_64_6_1.down c_64_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_14_0 : PLift (cut 64 14 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_14_1 : PLift (rest 64 14 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_14 : Rows 64 14 15 := single (bind c_64_14_0.down c_64_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_0 : PLift (cut 64 16 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_1 : PLift (cut 64 16 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_2 : PLift (cut 64 16 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_3 : PLift (cut 64 16 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_4 : PLift (cut 64 16 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_5 : PLift (cut 64 16 30 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_6 : PLift (cut 64 16 32 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_7 : PLift (cut 64 16 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_8 : PLift (cut 64 16 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_16_9 : PLift (rest 64 16 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_16 : Rows 64 16 17 := single (bind c_64_16_0.down (bind c_64_16_1.down (bind c_64_16_2.down (bind c_64_16_3.down (bind c_64_16_4.down (bind c_64_16_5.down (bind c_64_16_6.down (bind c_64_16_7.down (bind c_64_16_8.down c_64_16_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_41 : PLift (many 64 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_41 : Rows 64 41 42 := block c_64_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_69 : PLift (many 64 69 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_69 : Rows 64 69 70 := block c_64_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_90_0 : PLift (cut 64 90 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_90_1 : PLift (rest 64 90 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_90 : Rows 64 90 91 := single (bind c_64_90_0.down c_64_90_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_92_0 : PLift (cut 64 92 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_92_1 : PLift (rest 64 92 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_92 : Rows 64 92 93 := single (bind c_64_92_0.down c_64_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_105_0 : PLift (cut 64 105 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_105_1 : PLift (rest 64 105 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_105 : Rows 64 105 106 := single (bind c_64_105_0.down c_64_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_109_0 : PLift (cut 64 109 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_109_1 : PLift (rest 64 109 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_109 : Rows 64 109 110 := single (bind c_64_109_0.down c_64_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_9_0 : PLift (cut 65 9 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_9_1 : PLift (cut 65 9 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_9_2 : PLift (cut 65 9 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_9_3 : PLift (cut 65 9 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_9_4 : PLift (cut 65 9 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_9_5 : PLift (cut 65 9 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_9_6 : PLift (rest 65 9 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_9 : Rows 65 9 10 := single (bind c_65_9_0.down (bind c_65_9_1.down (bind c_65_9_2.down (bind c_65_9_3.down (bind c_65_9_4.down (bind c_65_9_5.down c_65_9_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_27_0 : PLift (cut 65 27 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_27_1 : PLift (cut 65 27 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_27_2 : PLift (cut 65 27 25 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_27_3 : PLift (rest 65 27 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_27 : Rows 65 27 28 := single (bind c_65_27_0.down (bind c_65_27_1.down (bind c_65_27_2.down c_65_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_31 : PLift (many 65 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_31 : Rows 65 31 32 := block c_65_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_52_0 : PLift (cut 65 52 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_52_1 : PLift (cut 65 52 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_52_2 : PLift (cut 65 52 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_52_3 : PLift (rest 65 52 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_52 : Rows 65 52 53 := single (bind c_65_52_0.down (bind c_65_52_1.down (bind c_65_52_2.down c_65_52_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_65 : PLift (many 65 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_65 : Rows 65 65 66 := block c_65_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_93_0 : PLift (cut 65 93 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_93_1 : PLift (rest 65 93 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_93 : Rows 65 93 94 := single (bind c_65_93_0.down c_65_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_96_0 : PLift (cut 65 96 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_96_1 : PLift (rest 65 96 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_96 : Rows 65 96 97 := single (bind c_65_96_0.down c_65_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_18_0 : PLift (cut 66 18 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_18_1 : PLift (cut 66 18 23 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_18_2 : PLift (rest 66 18 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_18 : Rows 66 18 19 := single (bind c_66_18_0.down (bind c_66_18_1.down c_66_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_0 : PLift (cut 66 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_1 : PLift (cut 66 23 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_2 : PLift (cut 66 23 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_3 : PLift (cut 66 23 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_4 : PLift (cut 66 23 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_5 : PLift (cut 66 23 33 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_6 : PLift (cut 66 23 37 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_7 : PLift (cut 66 23 40 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_23_8 : PLift (rest 66 23 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_23 : Rows 66 23 24 := single (bind c_66_23_0.down (bind c_66_23_1.down (bind c_66_23_2.down (bind c_66_23_3.down (bind c_66_23_4.down (bind c_66_23_5.down (bind c_66_23_6.down (bind c_66_23_7.down c_66_23_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_26_0 : PLift (cut 66 26 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_26_1 : PLift (rest 66 26 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_26 : Rows 66 26 27 := single (bind c_66_26_0.down c_66_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_43_0 : PLift (cut 66 43 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_43_1 : PLift (rest 66 43 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_43 : Rows 66 43 44 := single (bind c_66_43_0.down c_66_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_67_0 : PLift (cut 66 67 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_67_1 : PLift (rest 66 67 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_67 : Rows 66 67 68 := single (bind c_66_67_0.down c_66_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_68_0 : PLift (cut 66 68 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_68_1 : PLift (cut 66 68 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_68_2 : PLift (cut 66 68 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_68_3 : PLift (cut 66 68 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_68_4 : PLift (rest 66 68 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_68 : Rows 66 68 69 := single (bind c_66_68_0.down (bind c_66_68_1.down (bind c_66_68_2.down (bind c_66_68_3.down c_66_68_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_8_0 : PLift (cut 67 8 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_8_1 : PLift (cut 67 8 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_8_2 : PLift (cut 67 8 19 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_8_3 : PLift (cut 67 8 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_8_4 : PLift (cut 67 8 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_8_5 : PLift (rest 67 8 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_8 : Rows 67 8 9 := single (bind c_67_8_0.down (bind c_67_8_1.down (bind c_67_8_2.down (bind c_67_8_3.down (bind c_67_8_4.down c_67_8_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_11_0 : PLift (cut 67 11 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_11_1 : PLift (rest 67 11 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_11 : Rows 67 11 12 := single (bind c_67_11_0.down c_67_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_12_0 : PLift (cut 67 12 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_12_1 : PLift (cut 67 12 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_12_2 : PLift (cut 67 12 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_12_3 : PLift (cut 67 12 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_12_4 : PLift (rest 67 12 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_12 : Rows 67 12 13 := single (bind c_67_12_0.down (bind c_67_12_1.down (bind c_67_12_2.down (bind c_67_12_3.down c_67_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_31_0 : PLift (cut 67 31 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_31_1 : PLift (cut 67 31 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_31_2 : PLift (cut 67 31 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_31_3 : PLift (cut 67 31 26 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_31_4 : PLift (cut 67 31 37 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_31_5 : PLift (rest 67 31 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_31 : Rows 67 31 32 := single (bind c_67_31_0.down (bind c_67_31_1.down (bind c_67_31_2.down (bind c_67_31_3.down (bind c_67_31_4.down c_67_31_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_35_0 : PLift (cut 67 35 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_35_1 : PLift (rest 67 35 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_35 : Rows 67 35 36 := single (bind c_67_35_0.down c_67_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_37_0 : PLift (cut 67 37 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_37_1 : PLift (rest 67 37 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_37 : Rows 67 37 38 := single (bind c_67_37_0.down c_67_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_38_0 : PLift (cut 67 38 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_38_1 : PLift (cut 67 38 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_38_2 : PLift (cut 67 38 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_38_3 : PLift (cut 67 38 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_38_4 : PLift (cut 67 38 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_38_5 : PLift (rest 67 38 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_38 : Rows 67 38 39 := single (bind c_67_38_0.down (bind c_67_38_1.down (bind c_67_38_2.down (bind c_67_38_3.down (bind c_67_38_4.down c_67_38_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_52_0 : PLift (cut 67 52 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_52_1 : PLift (rest 67 52 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_52 : Rows 67 52 53 := single (bind c_67_52_0.down c_67_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_56_0 : PLift (cut 67 56 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_56_1 : PLift (cut 67 56 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_56_2 : PLift (rest 67 56 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_56 : Rows 67 56 57 := single (bind c_67_56_0.down (bind c_67_56_1.down c_67_56_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_91_0 : PLift (cut 67 91 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_91_1 : PLift (rest 67 91 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_91 : Rows 67 91 92 := single (bind c_67_91_0.down c_67_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_95 : PLift (many 67 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_95 : Rows 67 95 96 := block c_67_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_105_0 : PLift (cut 67 105 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_105_1 : PLift (rest 67 105 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_105 : Rows 67 105 106 := single (bind c_67_105_0.down c_67_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_106_0 : PLift (cut 67 106 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_106_1 : PLift (rest 67 106 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_106 : Rows 67 106 107 := single (bind c_67_106_0.down c_67_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_113 : PLift (many 67 113 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_113 : Rows 67 113 152 := block c_67_113.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_25_0 : PLift (cut 68 25 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_25_1 : PLift (cut 68 25 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_25_2 : PLift (cut 68 25 28 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_25_3 : PLift (cut 68 25 36 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_25_4 : PLift (rest 68 25 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_25 : Rows 68 25 26 := single (bind c_68_25_0.down (bind c_68_25_1.down (bind c_68_25_2.down (bind c_68_25_3.down c_68_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_34_0 : PLift (cut 68 34 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_34_1 : PLift (cut 68 34 9 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_34_2 : PLift (rest 68 34 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_34 : Rows 68 34 35 := single (bind c_68_34_0.down (bind c_68_34_1.down c_68_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_42 : PLift (many 68 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_42 : Rows 68 42 43 := block c_68_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_46 : PLift (many 68 46 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_46 : Rows 68 46 48 := block c_68_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_53 : PLift (many 68 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_53 : Rows 68 53 54 := block c_68_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_57_0 : PLift (cut 68 57 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_57_1 : PLift (cut 68 57 14 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_57_2 : PLift (rest 68 57 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_57 : Rows 68 57 58 := single (bind c_68_57_0.down (bind c_68_57_1.down c_68_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_60_0 : PLift (cut 68 60 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_60_1 : PLift (cut 68 60 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_60_2 : PLift (rest 68 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_60 : Rows 68 60 61 := single (bind c_68_60_0.down (bind c_68_60_1.down c_68_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_65_0 : PLift (cut 68 65 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_65_1 : PLift (rest 68 65 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_65 : Rows 68 65 66 := single (bind c_68_65_0.down c_68_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_76 : PLift (many 68 76 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_76 : Rows 68 76 79 := block c_68_76.down

end KThree.SupportBatch3
