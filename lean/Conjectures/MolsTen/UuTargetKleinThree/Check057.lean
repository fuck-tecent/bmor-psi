import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_40_0 : PLift (cut 57 40 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_40_1 : PLift (rest 57 40 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_40 : Rows 57 40 41 := single (bind c_57_40_0.down c_57_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_42 : PLift (many 57 42 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_42 : Rows 57 42 44 := block c_57_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_45_0 : PLift (cut 57 45 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_45_1 : PLift (cut 57 45 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_45_2 : PLift (rest 57 45 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_45 : Rows 57 45 46 := single (bind c_57_45_0.down (bind c_57_45_1.down c_57_45_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_47 : PLift (many 57 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_47 : Rows 57 47 48 := block c_57_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_63_0 : PLift (cut 57 63 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_63_1 : PLift (cut 57 63 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_63_2 : PLift (cut 57 63 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_63_3 : PLift (rest 57 63 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_63 : Rows 57 63 64 := single (bind c_57_63_0.down (bind c_57_63_1.down (bind c_57_63_2.down c_57_63_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_82_0 : PLift (cut 57 82 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_82_1 : PLift (rest 57 82 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_82 : Rows 57 82 83 := single (bind c_57_82_0.down c_57_82_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_106_0 : PLift (cut 57 106 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_106_1 : PLift (rest 57 106 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_106 : Rows 57 106 107 := single (bind c_57_106_0.down c_57_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_3_0 : PLift (cut 58 3 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_3_1 : PLift (cut 58 3 16 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_3_2 : PLift (cut 58 3 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_3_3 : PLift (rest 58 3 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_3 : Rows 58 3 4 := single (bind c_58_3_0.down (bind c_58_3_1.down (bind c_58_3_2.down c_58_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_0 : PLift (cut 58 20 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_1 : PLift (cut 58 20 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_2 : PLift (cut 58 20 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_3 : PLift (cut 58 20 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_4 : PLift (cut 58 20 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_5 : PLift (cut 58 20 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_6 : PLift (cut 58 20 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_7 : PLift (cut 58 20 39 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_20_8 : PLift (rest 58 20 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_20 : Rows 58 20 21 := single (bind c_58_20_0.down (bind c_58_20_1.down (bind c_58_20_2.down (bind c_58_20_3.down (bind c_58_20_4.down (bind c_58_20_5.down (bind c_58_20_6.down (bind c_58_20_7.down c_58_20_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_37_0 : PLift (cut 58 37 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_37_1 : PLift (rest 58 37 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_37 : Rows 58 37 38 := single (bind c_58_37_0.down c_58_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_42_0 : PLift (cut 58 42 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_42_1 : PLift (cut 58 42 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_42_2 : PLift (rest 58 42 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_42 : Rows 58 42 43 := single (bind c_58_42_0.down (bind c_58_42_1.down c_58_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_104 : PLift (many 58 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_104 : Rows 58 104 105 := block c_58_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_109_0 : PLift (cut 58 109 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_109_1 : PLift (cut 58 109 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_109_2 : PLift (rest 58 109 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_109 : Rows 58 109 110 := single (bind c_58_109_0.down (bind c_58_109_1.down c_58_109_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_111 : PLift (many 58 111 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_111 : Rows 58 111 112 := block c_58_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_16_0 : PLift (cut 59 16 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_16_1 : PLift (rest 59 16 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_16 : Rows 59 16 17 := single (bind c_59_16_0.down c_59_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_37 : PLift (many 59 37 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_37 : Rows 59 37 40 := block c_59_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_55 : PLift (many 59 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_55 : Rows 59 55 56 := block c_59_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_2_0 : PLift (cut 60 2 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_2_1 : PLift (cut 60 2 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_2_2 : PLift (rest 60 2 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_2 : Rows 60 2 3 := single (bind c_60_2_0.down (bind c_60_2_1.down c_60_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_3_0 : PLift (cut 60 3 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_3_1 : PLift (cut 60 3 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_3_2 : PLift (rest 60 3 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_3 : Rows 60 3 4 := single (bind c_60_3_0.down (bind c_60_3_1.down c_60_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_33_0 : PLift (cut 60 33 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_33_1 : PLift (cut 60 33 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_33_2 : PLift (cut 60 33 26 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_33_3 : PLift (cut 60 33 41 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_33_4 : PLift (rest 60 33 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_33 : Rows 60 33 34 := single (bind c_60_33_0.down (bind c_60_33_1.down (bind c_60_33_2.down (bind c_60_33_3.down c_60_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_40_0 : PLift (cut 60 40 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_40_1 : PLift (rest 60 40 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_40 : Rows 60 40 41 := single (bind c_60_40_0.down c_60_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_52_0 : PLift (cut 60 52 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_52_1 : PLift (cut 60 52 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_52_2 : PLift (rest 60 52 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_52 : Rows 60 52 53 := single (bind c_60_52_0.down (bind c_60_52_1.down c_60_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_56_0 : PLift (cut 60 56 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_56_1 : PLift (cut 60 56 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_56_2 : PLift (cut 60 56 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_56_3 : PLift (cut 60 56 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_56_4 : PLift (rest 60 56 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_56 : Rows 60 56 57 := single (bind c_60_56_0.down (bind c_60_56_1.down (bind c_60_56_2.down (bind c_60_56_3.down c_60_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_74_0 : PLift (cut 60 74 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_74_1 : PLift (cut 60 74 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_74_2 : PLift (cut 60 74 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_74_3 : PLift (cut 60 74 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_74_4 : PLift (rest 60 74 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_74 : Rows 60 74 75 := single (bind c_60_74_0.down (bind c_60_74_1.down (bind c_60_74_2.down (bind c_60_74_3.down c_60_74_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_108 : PLift (many 60 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_108 : Rows 60 108 109 := block c_60_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_7_0 : PLift (cut 61 7 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_7_1 : PLift (cut 61 7 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_7_2 : PLift (cut 61 7 22 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_7_3 : PLift (rest 61 7 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_7 : Rows 61 7 8 := single (bind c_61_7_0.down (bind c_61_7_1.down (bind c_61_7_2.down c_61_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_16_0 : PLift (cut 61 16 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_16_1 : PLift (cut 61 16 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_16_2 : PLift (cut 61 16 17 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_16_3 : PLift (cut 61 16 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_16_4 : PLift (cut 61 16 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_16_5 : PLift (rest 61 16 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_16 : Rows 61 16 17 := single (bind c_61_16_0.down (bind c_61_16_1.down (bind c_61_16_2.down (bind c_61_16_3.down (bind c_61_16_4.down c_61_16_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_27_0 : PLift (cut 61 27 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_27_1 : PLift (cut 61 27 17 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_27_2 : PLift (cut 61 27 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_27_3 : PLift (cut 61 27 33 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_27_4 : PLift (cut 61 27 49 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_27_5 : PLift (rest 61 27 51 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_27 : Rows 61 27 28 := single (bind c_61_27_0.down (bind c_61_27_1.down (bind c_61_27_2.down (bind c_61_27_3.down (bind c_61_27_4.down c_61_27_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_38_0 : PLift (cut 61 38 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_38_1 : PLift (rest 61 38 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_38 : Rows 61 38 39 := single (bind c_61_38_0.down c_61_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_44_0 : PLift (cut 61 44 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_44_1 : PLift (rest 61 44 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_44 : Rows 61 44 45 := single (bind c_61_44_0.down c_61_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_82 : PLift (many 61 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_82 : Rows 61 82 84 := block c_61_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_97_0 : PLift (cut 61 97 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_97_1 : PLift (rest 61 97 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_97 : Rows 61 97 98 := single (bind c_61_97_0.down c_61_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_108 : PLift (many 61 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_108 : Rows 61 108 109 := block c_61_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_9_0 : PLift (cut 62 9 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_9_1 : PLift (cut 62 9 16 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_9_2 : PLift (rest 62 9 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_9 : Rows 62 9 10 := single (bind c_62_9_0.down (bind c_62_9_1.down c_62_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_31_0 : PLift (cut 62 31 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_31_1 : PLift (cut 62 31 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_31_2 : PLift (rest 62 31 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_31 : Rows 62 31 32 := single (bind c_62_31_0.down (bind c_62_31_1.down c_62_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_40_0 : PLift (cut 62 40 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_40_1 : PLift (rest 62 40 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_40 : Rows 62 40 41 := single (bind c_62_40_0.down c_62_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_42_0 : PLift (cut 62 42 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_42_1 : PLift (rest 62 42 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_42 : Rows 62 42 43 := single (bind c_62_42_0.down c_62_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_46_0 : PLift (cut 62 46 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_46_1 : PLift (rest 62 46 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_46 : Rows 62 46 47 := single (bind c_62_46_0.down c_62_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_49_0 : PLift (cut 62 49 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_49_1 : PLift (cut 62 49 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_49_2 : PLift (rest 62 49 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_49 : Rows 62 49 50 := single (bind c_62_49_0.down (bind c_62_49_1.down c_62_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_65 : PLift (many 62 65 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_65 : Rows 62 65 67 := block c_62_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_14_0 : PLift (cut 63 14 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_14_1 : PLift (cut 63 14 11 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_14_2 : PLift (cut 63 14 23 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_14_3 : PLift (rest 63 14 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_14 : Rows 63 14 15 := single (bind c_63_14_0.down (bind c_63_14_1.down (bind c_63_14_2.down c_63_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_22_0 : PLift (cut 63 22 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_22_1 : PLift (cut 63 22 28 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_22_2 : PLift (rest 63 22 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_22 : Rows 63 22 23 := single (bind c_63_22_0.down (bind c_63_22_1.down c_63_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_24_0 : PLift (cut 63 24 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_24_1 : PLift (cut 63 24 38 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_24_2 : PLift (cut 63 24 41 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_24_3 : PLift (rest 63 24 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_24 : Rows 63 24 25 := single (bind c_63_24_0.down (bind c_63_24_1.down (bind c_63_24_2.down c_63_24_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_38_0 : PLift (cut 63 38 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_38_1 : PLift (rest 63 38 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_38 : Rows 63 38 39 := single (bind c_63_38_0.down c_63_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_48 : PLift (many 63 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_48 : Rows 63 48 49 := block c_63_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_51 : PLift (many 63 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_51 : Rows 63 51 52 := block c_63_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_88_0 : PLift (cut 63 88 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_88_1 : PLift (rest 63 88 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_88 : Rows 63 88 89 := single (bind c_63_88_0.down c_63_88_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_107_0 : PLift (cut 63 107 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_107_1 : PLift (rest 63 107 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_107 : Rows 63 107 108 := single (bind c_63_107_0.down c_63_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_9_0 : PLift (cut 64 9 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_9_1 : PLift (cut 64 9 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_9_2 : PLift (cut 64 9 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_9_3 : PLift (cut 64 9 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_9_4 : PLift (cut 64 9 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_9_5 : PLift (cut 64 9 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_9_6 : PLift (rest 64 9 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_9 : Rows 64 9 10 := single (bind c_64_9_0.down (bind c_64_9_1.down (bind c_64_9_2.down (bind c_64_9_3.down (bind c_64_9_4.down (bind c_64_9_5.down c_64_9_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_0 : PLift (cut 64 36 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_1 : PLift (cut 64 36 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_2 : PLift (cut 64 36 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_3 : PLift (cut 64 36 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_4 : PLift (cut 64 36 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_5 : PLift (cut 64 36 39 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_6 : PLift (cut 64 36 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_7 : PLift (cut 64 36 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_36_8 : PLift (rest 64 36 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_36 : Rows 64 36 37 := single (bind c_64_36_0.down (bind c_64_36_1.down (bind c_64_36_2.down (bind c_64_36_3.down (bind c_64_36_4.down (bind c_64_36_5.down (bind c_64_36_6.down (bind c_64_36_7.down c_64_36_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_39 : PLift (many 64 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_39 : Rows 64 39 40 := block c_64_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_48_0 : PLift (cut 64 48 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_48_1 : PLift (rest 64 48 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_48 : Rows 64 48 49 := single (bind c_64_48_0.down c_64_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_74 : PLift (many 64 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_74 : Rows 64 74 75 := block c_64_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_95_0 : PLift (cut 64 95 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_95_1 : PLift (rest 64 95 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_95 : Rows 64 95 96 := single (bind c_64_95_0.down c_64_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_106 : PLift (many 64 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_106 : Rows 64 106 107 := block c_64_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_8_0 : PLift (cut 65 8 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_8_1 : PLift (cut 65 8 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_8_2 : PLift (cut 65 8 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_8_3 : PLift (cut 65 8 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_8_4 : PLift (rest 65 8 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_8 : Rows 65 8 9 := single (bind c_65_8_0.down (bind c_65_8_1.down (bind c_65_8_2.down (bind c_65_8_3.down c_65_8_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_13_0 : PLift (cut 65 13 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_13_1 : PLift (cut 65 13 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_13_2 : PLift (cut 65 13 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_13_3 : PLift (cut 65 13 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_13_4 : PLift (cut 65 13 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_13_5 : PLift (cut 65 13 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_13_6 : PLift (rest 65 13 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_13 : Rows 65 13 14 := single (bind c_65_13_0.down (bind c_65_13_1.down (bind c_65_13_2.down (bind c_65_13_3.down (bind c_65_13_4.down (bind c_65_13_5.down c_65_13_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_22_0 : PLift (cut 65 22 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_22_1 : PLift (rest 65 22 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_22 : Rows 65 22 23 := single (bind c_65_22_0.down c_65_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_32_0 : PLift (cut 65 32 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_32_1 : PLift (cut 65 32 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_32_2 : PLift (cut 65 32 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_32_3 : PLift (cut 65 32 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_32_4 : PLift (cut 65 32 34 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_32_5 : PLift (rest 65 32 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_32 : Rows 65 32 33 := single (bind c_65_32_0.down (bind c_65_32_1.down (bind c_65_32_2.down (bind c_65_32_3.down (bind c_65_32_4.down c_65_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_86 : PLift (many 65 86 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_86 : Rows 65 86 87 := block c_65_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_99_0 : PLift (cut 65 99 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_99_1 : PLift (rest 65 99 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_99 : Rows 65 99 100 := single (bind c_65_99_0.down c_65_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_14_0 : PLift (cut 66 14 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_14_1 : PLift (cut 66 14 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_14_2 : PLift (rest 66 14 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_14 : Rows 66 14 15 := single (bind c_66_14_0.down (bind c_66_14_1.down c_66_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_15_0 : PLift (cut 66 15 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_15_1 : PLift (rest 66 15 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_15 : Rows 66 15 16 := single (bind c_66_15_0.down c_66_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_16 : PLift (many 66 16 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_16 : Rows 66 16 17 := block c_66_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_22_0 : PLift (cut 66 22 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_22_1 : PLift (cut 66 22 30 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_22_2 : PLift (rest 66 22 51 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_22 : Rows 66 22 23 := single (bind c_66_22_0.down (bind c_66_22_1.down c_66_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_30_0 : PLift (cut 66 30 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_30_1 : PLift (cut 66 30 27 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_30_2 : PLift (cut 66 30 40 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_30_3 : PLift (rest 66 30 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_30 : Rows 66 30 31 := single (bind c_66_30_0.down (bind c_66_30_1.down (bind c_66_30_2.down c_66_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_56_0 : PLift (cut 66 56 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_56_1 : PLift (cut 66 56 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_56_2 : PLift (cut 66 56 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_56_3 : PLift (cut 66 56 13 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_56_4 : PLift (rest 66 56 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_56 : Rows 66 56 57 := single (bind c_66_56_0.down (bind c_66_56_1.down (bind c_66_56_2.down (bind c_66_56_3.down c_66_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_74_0 : PLift (cut 66 74 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_74_1 : PLift (rest 66 74 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_74 : Rows 66 74 75 := single (bind c_66_74_0.down c_66_74_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_90 : PLift (many 66 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_90 : Rows 66 90 91 := block c_66_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_108 : PLift (many 66 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_108 : Rows 66 108 109 := block c_66_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_110_0 : PLift (cut 66 110 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_110_1 : PLift (cut 66 110 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_110_2 : PLift (rest 66 110 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_110 : Rows 66 110 111 := single (bind c_66_110_0.down (bind c_66_110_1.down c_66_110_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_22_0 : PLift (cut 67 22 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_22_1 : PLift (cut 67 22 12 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_22_2 : PLift (cut 67 22 35 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_22_3 : PLift (rest 67 22 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_22 : Rows 67 22 23 := single (bind c_67_22_0.down (bind c_67_22_1.down (bind c_67_22_2.down c_67_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_33_0 : PLift (cut 67 33 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_33_1 : PLift (rest 67 33 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_33 : Rows 67 33 34 := single (bind c_67_33_0.down c_67_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_40_0 : PLift (cut 67 40 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_40_1 : PLift (cut 67 40 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_40_2 : PLift (rest 67 40 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_40 : Rows 67 40 41 := single (bind c_67_40_0.down (bind c_67_40_1.down c_67_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_60_0 : PLift (cut 67 60 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_60_1 : PLift (cut 67 60 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_60_2 : PLift (cut 67 60 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_60_3 : PLift (cut 67 60 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_60_4 : PLift (rest 67 60 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_60 : Rows 67 60 61 := single (bind c_67_60_0.down (bind c_67_60_1.down (bind c_67_60_2.down (bind c_67_60_3.down c_67_60_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_71_0 : PLift (cut 67 71 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_71_1 : PLift (cut 67 71 11 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_71_2 : PLift (cut 67 71 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_71_3 : PLift (rest 67 71 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_71 : Rows 67 71 72 := single (bind c_67_71_0.down (bind c_67_71_1.down (bind c_67_71_2.down c_67_71_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_73_0 : PLift (cut 67 73 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_73_1 : PLift (rest 67 73 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_73 : Rows 67 73 74 := single (bind c_67_73_0.down c_67_73_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_74 : PLift (many 67 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_74 : Rows 67 74 75 := block c_67_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_100_0 : PLift (cut 67 100 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_100_1 : PLift (rest 67 100 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_100 : Rows 67 100 101 := single (bind c_67_100_0.down c_67_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_8 : PLift (many 68 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_8 : Rows 68 8 9 := block c_68_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_10_0 : PLift (cut 68 10 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_10_1 : PLift (cut 68 10 1 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_10_2 : PLift (rest 68 10 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_10 : Rows 68 10 11 := single (bind c_68_10_0.down (bind c_68_10_1.down c_68_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_17_0 : PLift (cut 68 17 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_17_1 : PLift (rest 68 17 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_17 : Rows 68 17 18 := single (bind c_68_17_0.down c_68_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_18_0 : PLift (cut 68 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_18_1 : PLift (cut 68 18 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_18_2 : PLift (cut 68 18 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_18_3 : PLift (cut 68 18 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_18_4 : PLift (cut 68 18 25 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_18_5 : PLift (rest 68 18 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_18 : Rows 68 18 19 := single (bind c_68_18_0.down (bind c_68_18_1.down (bind c_68_18_2.down (bind c_68_18_3.down (bind c_68_18_4.down c_68_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_30_0 : PLift (cut 68 30 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_30_1 : PLift (cut 68 30 25 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_30_2 : PLift (rest 68 30 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_30 : Rows 68 30 31 := single (bind c_68_30_0.down (bind c_68_30_1.down c_68_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_39 : PLift (many 68 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_39 : Rows 68 39 40 := block c_68_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_40_0 : PLift (cut 68 40 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_40_1 : PLift (rest 68 40 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_40 : Rows 68 40 41 := single (bind c_68_40_0.down c_68_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_50_0 : PLift (cut 68 50 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_50_1 : PLift (cut 68 50 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_50_2 : PLift (rest 68 50 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_50 : Rows 68 50 51 := single (bind c_68_50_0.down (bind c_68_50_1.down c_68_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_68_0 : PLift (cut 68 68 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_68_1 : PLift (cut 68 68 16 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_68_2 : PLift (rest 68 68 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_68 : Rows 68 68 69 := single (bind c_68_68_0.down (bind c_68_68_1.down c_68_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_92 : PLift (many 68 92 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_92 : Rows 68 92 94 := block c_68_92.down

end KThree.SupportBatch3
