import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_7_0 : PLift (cut 45 7 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_7_1 : PLift (cut 45 7 8 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_7_2 : PLift (cut 45 7 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_7_3 : PLift (cut 45 7 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_7_4 : PLift (rest 45 7 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_7 : Rows 45 7 8 := single (bind c_45_7_0.down (bind c_45_7_1.down (bind c_45_7_2.down (bind c_45_7_3.down c_45_7_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_15_0 : PLift (cut 45 15 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_15_1 : PLift (cut 45 15 26 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_15_2 : PLift (rest 45 15 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_15 : Rows 45 15 16 := single (bind c_45_15_0.down (bind c_45_15_1.down c_45_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_27_0 : PLift (cut 45 27 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_27_1 : PLift (cut 45 27 13 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_27_2 : PLift (rest 45 27 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_27 : Rows 45 27 28 := single (bind c_45_27_0.down (bind c_45_27_1.down c_45_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_28 : PLift (many 45 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_28 : Rows 45 28 29 := block c_45_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_33_0 : PLift (cut 45 33 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_33_1 : PLift (cut 45 33 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_33_2 : PLift (cut 45 33 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_33_3 : PLift (cut 45 33 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_33_4 : PLift (rest 45 33 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_33 : Rows 45 33 34 := single (bind c_45_33_0.down (bind c_45_33_1.down (bind c_45_33_2.down (bind c_45_33_3.down c_45_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_69_0 : PLift (cut 45 69 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_69_1 : PLift (cut 45 69 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_69_2 : PLift (cut 45 69 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_69_3 : PLift (cut 45 69 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_69_4 : PLift (cut 45 69 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_69_5 : PLift (rest 45 69 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_69 : Rows 45 69 70 := single (bind c_45_69_0.down (bind c_45_69_1.down (bind c_45_69_2.down (bind c_45_69_3.down (bind c_45_69_4.down c_45_69_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_86_0 : PLift (cut 45 86 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_86_1 : PLift (rest 45 86 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_86 : Rows 45 86 87 := single (bind c_45_86_0.down c_45_86_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_87_0 : PLift (cut 45 87 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_87_1 : PLift (rest 45 87 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_87 : Rows 45 87 88 := single (bind c_45_87_0.down c_45_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_88 : PLift (many 45 88 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_88 : Rows 45 88 91 := block c_45_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_98 : PLift (many 45 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_98 : Rows 45 98 99 := block c_45_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_6 : PLift (many 46 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_6 : Rows 46 6 8 := block c_46_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_20_0 : PLift (cut 46 20 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_20_1 : PLift (cut 46 20 29 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_20_2 : PLift (rest 46 20 51 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_20 : Rows 46 20 21 := single (bind c_46_20_0.down (bind c_46_20_1.down c_46_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_24_0 : PLift (cut 46 24 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_24_1 : PLift (cut 46 24 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_24_2 : PLift (cut 46 24 34 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_24_3 : PLift (cut 46 24 42 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_24_4 : PLift (rest 46 24 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_24 : Rows 46 24 25 := single (bind c_46_24_0.down (bind c_46_24_1.down (bind c_46_24_2.down (bind c_46_24_3.down c_46_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_28_0 : PLift (cut 46 28 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_28_1 : PLift (cut 46 28 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_28_2 : PLift (cut 46 28 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_28_3 : PLift (cut 46 28 27 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_28_4 : PLift (cut 46 28 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_28_5 : PLift (rest 46 28 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_28 : Rows 46 28 29 := single (bind c_46_28_0.down (bind c_46_28_1.down (bind c_46_28_2.down (bind c_46_28_3.down (bind c_46_28_4.down c_46_28_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_0 : PLift (cut 46 34 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_1 : PLift (cut 46 34 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_2 : PLift (cut 46 34 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_3 : PLift (cut 46 34 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_4 : PLift (cut 46 34 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_5 : PLift (cut 46 34 37 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_6 : PLift (cut 46 34 40 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_7 : PLift (cut 46 34 42 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_34_8 : PLift (rest 46 34 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_34 : Rows 46 34 35 := single (bind c_46_34_0.down (bind c_46_34_1.down (bind c_46_34_2.down (bind c_46_34_3.down (bind c_46_34_4.down (bind c_46_34_5.down (bind c_46_34_6.down (bind c_46_34_7.down c_46_34_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_35_0 : PLift (cut 46 35 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_35_1 : PLift (cut 46 35 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_35_2 : PLift (rest 46 35 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_35 : Rows 46 35 36 := single (bind c_46_35_0.down (bind c_46_35_1.down c_46_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_63 : PLift (many 46 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_63 : Rows 46 63 64 := block c_46_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_66_0 : PLift (cut 46 66 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_66_1 : PLift (cut 46 66 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_66_2 : PLift (cut 46 66 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_66_3 : PLift (cut 46 66 21 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_66_4 : PLift (rest 46 66 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_66 : Rows 46 66 67 := single (bind c_46_66_0.down (bind c_46_66_1.down (bind c_46_66_2.down (bind c_46_66_3.down c_46_66_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_84 : PLift (many 46 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_84 : Rows 46 84 85 := block c_46_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_104 : PLift (many 46 104 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_104 : Rows 46 104 106 := block c_46_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_111_0 : PLift (cut 46 111 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_111_1 : PLift (rest 46 111 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_111 : Rows 46 111 112 := single (bind c_46_111_0.down c_46_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_0 : PLift (cut 47 31 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_1 : PLift (cut 47 31 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_2 : PLift (cut 47 31 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_3 : PLift (cut 47 31 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_4 : PLift (cut 47 31 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_5 : PLift (cut 47 31 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_6 : PLift (cut 47 31 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_7 : PLift (cut 47 31 25 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_8 : PLift (cut 47 31 38 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_31_9 : PLift (rest 47 31 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_31 : Rows 47 31 32 := single (bind c_47_31_0.down (bind c_47_31_1.down (bind c_47_31_2.down (bind c_47_31_3.down (bind c_47_31_4.down (bind c_47_31_5.down (bind c_47_31_6.down (bind c_47_31_7.down (bind c_47_31_8.down c_47_31_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_39_0 : PLift (cut 47 39 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_39_1 : PLift (cut 47 39 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_39_2 : PLift (cut 47 39 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_39_3 : PLift (cut 47 39 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_39_4 : PLift (rest 47 39 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_39 : Rows 47 39 40 := single (bind c_47_39_0.down (bind c_47_39_1.down (bind c_47_39_2.down (bind c_47_39_3.down c_47_39_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_41_0 : PLift (cut 47 41 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_41_1 : PLift (cut 47 41 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_41_2 : PLift (cut 47 41 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_41_3 : PLift (cut 47 41 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_41_4 : PLift (cut 47 41 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_41_5 : PLift (cut 47 41 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_41_6 : PLift (rest 47 41 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_41 : Rows 47 41 42 := single (bind c_47_41_0.down (bind c_47_41_1.down (bind c_47_41_2.down (bind c_47_41_3.down (bind c_47_41_4.down (bind c_47_41_5.down c_47_41_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_53_0 : PLift (cut 47 53 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_53_1 : PLift (cut 47 53 7 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_53_2 : PLift (cut 47 53 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_53_3 : PLift (rest 47 53 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_53 : Rows 47 53 54 := single (bind c_47_53_0.down (bind c_47_53_1.down (bind c_47_53_2.down c_47_53_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_58_0 : PLift (cut 47 58 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_58_1 : PLift (rest 47 58 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_58 : Rows 47 58 59 := single (bind c_47_58_0.down c_47_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_86_0 : PLift (cut 47 86 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_86_1 : PLift (cut 47 86 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_86_2 : PLift (cut 47 86 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_86_3 : PLift (rest 47 86 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_86 : Rows 47 86 87 := single (bind c_47_86_0.down (bind c_47_86_1.down (bind c_47_86_2.down c_47_86_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_0 : PLift (cut 48 2 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_1 : PLift (cut 48 2 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_2 : PLift (cut 48 2 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_3 : PLift (cut 48 2 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_4 : PLift (cut 48 2 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_5 : PLift (cut 48 2 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_6 : PLift (cut 48 2 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_7 : PLift (cut 48 2 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_2_8 : PLift (rest 48 2 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_2 : Rows 48 2 3 := single (bind c_48_2_0.down (bind c_48_2_1.down (bind c_48_2_2.down (bind c_48_2_3.down (bind c_48_2_4.down (bind c_48_2_5.down (bind c_48_2_6.down (bind c_48_2_7.down c_48_2_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_5_0 : PLift (cut 48 5 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_5_1 : PLift (cut 48 5 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_5_2 : PLift (cut 48 5 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_5_3 : PLift (cut 48 5 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_5_4 : PLift (cut 48 5 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_5_5 : PLift (rest 48 5 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_5 : Rows 48 5 6 := single (bind c_48_5_0.down (bind c_48_5_1.down (bind c_48_5_2.down (bind c_48_5_3.down (bind c_48_5_4.down c_48_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_0 : PLift (cut 48 29 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_1 : PLift (cut 48 29 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_2 : PLift (cut 48 29 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_3 : PLift (cut 48 29 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_4 : PLift (cut 48 29 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_5 : PLift (cut 48 29 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_6 : PLift (cut 48 29 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_7 : PLift (cut 48 29 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_8 : PLift (cut 48 29 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_9 : PLift (cut 48 29 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_10 : PLift (cut 48 29 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_11 : PLift (cut 48 29 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_12 : PLift (cut 48 29 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_13 : PLift (cut 48 29 40 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_29_14 : PLift (rest 48 29 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_29 : Rows 48 29 30 := single (bind c_48_29_0.down (bind c_48_29_1.down (bind c_48_29_2.down (bind c_48_29_3.down (bind c_48_29_4.down (bind c_48_29_5.down (bind c_48_29_6.down (bind c_48_29_7.down (bind c_48_29_8.down (bind c_48_29_9.down (bind c_48_29_10.down (bind c_48_29_11.down (bind c_48_29_12.down (bind c_48_29_13.down c_48_29_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_42_0 : PLift (cut 48 42 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_42_1 : PLift (cut 48 42 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_42_2 : PLift (rest 48 42 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_42 : Rows 48 42 43 := single (bind c_48_42_0.down (bind c_48_42_1.down c_48_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_48_0 : PLift (cut 48 48 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_48_1 : PLift (cut 48 48 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_48_2 : PLift (cut 48 48 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_48_3 : PLift (cut 48 48 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_48_4 : PLift (cut 48 48 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_48_5 : PLift (cut 48 48 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_48_6 : PLift (rest 48 48 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_48 : Rows 48 48 49 := single (bind c_48_48_0.down (bind c_48_48_1.down (bind c_48_48_2.down (bind c_48_48_3.down (bind c_48_48_4.down (bind c_48_48_5.down c_48_48_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_65_0 : PLift (cut 48 65 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_65_1 : PLift (cut 48 65 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_65_2 : PLift (cut 48 65 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_65_3 : PLift (cut 48 65 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_65_4 : PLift (rest 48 65 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_65 : Rows 48 65 66 := single (bind c_48_65_0.down (bind c_48_65_1.down (bind c_48_65_2.down (bind c_48_65_3.down c_48_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_87 : PLift (many 48 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_87 : Rows 48 87 89 := block c_48_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_107_0 : PLift (cut 48 107 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_107_1 : PLift (rest 48 107 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_107 : Rows 48 107 108 := single (bind c_48_107_0.down c_48_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_29_0 : PLift (cut 49 29 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_29_1 : PLift (cut 49 29 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_29_2 : PLift (cut 49 29 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_29_3 : PLift (cut 49 29 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_29_4 : PLift (cut 49 29 29 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_29_5 : PLift (cut 49 29 39 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_29_6 : PLift (rest 49 29 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_29 : Rows 49 29 30 := single (bind c_49_29_0.down (bind c_49_29_1.down (bind c_49_29_2.down (bind c_49_29_3.down (bind c_49_29_4.down (bind c_49_29_5.down c_49_29_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_31_0 : PLift (cut 49 31 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_31_1 : PLift (cut 49 31 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_31_2 : PLift (cut 49 31 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_31_3 : PLift (cut 49 31 29 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_31_4 : PLift (rest 49 31 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_31 : Rows 49 31 32 := single (bind c_49_31_0.down (bind c_49_31_1.down (bind c_49_31_2.down (bind c_49_31_3.down c_49_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_43_0 : PLift (cut 49 43 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_43_1 : PLift (cut 49 43 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_43_2 : PLift (rest 49 43 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_43 : Rows 49 43 44 := single (bind c_49_43_0.down (bind c_49_43_1.down c_49_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_47 : PLift (many 49 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_47 : Rows 49 47 48 := block c_49_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_56_0 : PLift (cut 49 56 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_56_1 : PLift (cut 49 56 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_56_2 : PLift (rest 49 56 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_56 : Rows 49 56 57 := single (bind c_49_56_0.down (bind c_49_56_1.down c_49_56_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_57_0 : PLift (cut 49 57 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_57_1 : PLift (rest 49 57 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_57 : Rows 49 57 58 := single (bind c_49_57_0.down c_49_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_88 : PLift (many 49 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_88 : Rows 49 88 90 := block c_49_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_97_0 : PLift (cut 49 97 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_97_1 : PLift (rest 49 97 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_97 : Rows 49 97 98 := single (bind c_49_97_0.down c_49_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_100 : PLift (many 49 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_100 : Rows 49 100 101 := block c_49_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_102_0 : PLift (cut 49 102 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_102_1 : PLift (rest 49 102 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_102 : Rows 49 102 103 := single (bind c_49_102_0.down c_49_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_17_0 : PLift (cut 50 17 0 43 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_17_1 : PLift (rest 50 17 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_17 : Rows 50 17 18 := single (bind c_50_17_0.down c_50_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_25 : PLift (many 50 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_25 : Rows 50 25 26 := block c_50_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_60_0 : PLift (cut 50 60 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_60_1 : PLift (cut 50 60 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_60_2 : PLift (cut 50 60 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_60_3 : PLift (cut 50 60 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_60_4 : PLift (rest 50 60 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_60 : Rows 50 60 61 := single (bind c_50_60_0.down (bind c_50_60_1.down (bind c_50_60_2.down (bind c_50_60_3.down c_50_60_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_65_0 : PLift (cut 50 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_65_1 : PLift (rest 50 65 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_65 : Rows 50 65 66 := single (bind c_50_65_0.down c_50_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_67_0 : PLift (cut 50 67 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_67_1 : PLift (rest 50 67 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_67 : Rows 50 67 68 := single (bind c_50_67_0.down c_50_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_9_0 : PLift (cut 51 9 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_9_1 : PLift (cut 51 9 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_9_2 : PLift (rest 51 9 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_9 : Rows 51 9 10 := single (bind c_51_9_0.down (bind c_51_9_1.down c_51_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_15_0 : PLift (cut 51 15 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_15_1 : PLift (rest 51 15 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_15 : Rows 51 15 16 := single (bind c_51_15_0.down c_51_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_38_0 : PLift (cut 51 38 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_38_1 : PLift (rest 51 38 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_38 : Rows 51 38 39 := single (bind c_51_38_0.down c_51_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_42_0 : PLift (cut 51 42 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_42_1 : PLift (rest 51 42 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_42 : Rows 51 42 43 := single (bind c_51_42_0.down c_51_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_49_0 : PLift (cut 51 49 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_49_1 : PLift (cut 51 49 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_49_2 : PLift (cut 51 49 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_49_3 : PLift (rest 51 49 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_49 : Rows 51 49 50 := single (bind c_51_49_0.down (bind c_51_49_1.down (bind c_51_49_2.down c_51_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_50_0 : PLift (cut 51 50 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_50_1 : PLift (rest 51 50 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_50 : Rows 51 50 51 := single (bind c_51_50_0.down c_51_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_81_0 : PLift (cut 51 81 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_81_1 : PLift (rest 51 81 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_81 : Rows 51 81 82 := single (bind c_51_81_0.down c_51_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_96 : PLift (many 51 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_96 : Rows 51 96 97 := block c_51_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_104 : PLift (many 51 104 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_104 : Rows 51 104 106 := block c_51_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_107_0 : PLift (cut 51 107 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_107_1 : PLift (cut 51 107 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_107_2 : PLift (cut 51 107 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_107_3 : PLift (rest 51 107 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_107 : Rows 51 107 108 := single (bind c_51_107_0.down (bind c_51_107_1.down (bind c_51_107_2.down c_51_107_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_1 : PLift (many 52 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_1 : Rows 52 1 2 := block c_52_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_2_0 : PLift (cut 52 2 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_2_1 : PLift (rest 52 2 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_2 : Rows 52 2 3 := single (bind c_52_2_0.down c_52_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_0 : PLift (cut 52 21 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_1 : PLift (cut 52 21 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_2 : PLift (cut 52 21 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_3 : PLift (cut 52 21 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_4 : PLift (cut 52 21 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_5 : PLift (cut 52 21 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_6 : PLift (cut 52 21 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_21_7 : PLift (rest 52 21 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_21 : Rows 52 21 22 := single (bind c_52_21_0.down (bind c_52_21_1.down (bind c_52_21_2.down (bind c_52_21_3.down (bind c_52_21_4.down (bind c_52_21_5.down (bind c_52_21_6.down c_52_21_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_35_0 : PLift (cut 52 35 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_35_1 : PLift (cut 52 35 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_35_2 : PLift (cut 52 35 30 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_35_3 : PLift (rest 52 35 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_35 : Rows 52 35 36 := single (bind c_52_35_0.down (bind c_52_35_1.down (bind c_52_35_2.down c_52_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_41_0 : PLift (cut 52 41 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_41_1 : PLift (rest 52 41 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_41 : Rows 52 41 42 := single (bind c_52_41_0.down c_52_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_45_0 : PLift (cut 52 45 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_45_1 : PLift (rest 52 45 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_45 : Rows 52 45 46 := single (bind c_52_45_0.down c_52_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_55_0 : PLift (cut 52 55 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_55_1 : PLift (rest 52 55 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_55 : Rows 52 55 56 := single (bind c_52_55_0.down c_52_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_60_0 : PLift (cut 52 60 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_60_1 : PLift (cut 52 60 18 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_60_2 : PLift (rest 52 60 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_60 : Rows 52 60 61 := single (bind c_52_60_0.down (bind c_52_60_1.down c_52_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_63_0 : PLift (cut 52 63 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_63_1 : PLift (cut 52 63 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_63_2 : PLift (rest 52 63 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_63 : Rows 52 63 64 := single (bind c_52_63_0.down (bind c_52_63_1.down c_52_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_84_0 : PLift (cut 52 84 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_84_1 : PLift (cut 52 84 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_84_2 : PLift (rest 52 84 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_84 : Rows 52 84 85 := single (bind c_52_84_0.down (bind c_52_84_1.down c_52_84_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_85 : PLift (many 52 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_85 : Rows 52 85 86 := block c_52_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_105_0 : PLift (cut 52 105 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_105_1 : PLift (rest 52 105 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_105 : Rows 52 105 106 := single (bind c_52_105_0.down c_52_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_15_0 : PLift (cut 53 15 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_15_1 : PLift (cut 53 15 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_15_2 : PLift (cut 53 15 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_15_3 : PLift (cut 53 15 23 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_15_4 : PLift (rest 53 15 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_15 : Rows 53 15 16 := single (bind c_53_15_0.down (bind c_53_15_1.down (bind c_53_15_2.down (bind c_53_15_3.down c_53_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_21_0 : PLift (cut 53 21 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_21_1 : PLift (cut 53 21 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_21_2 : PLift (cut 53 21 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_21_3 : PLift (cut 53 21 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_21_4 : PLift (cut 53 21 29 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_21_5 : PLift (rest 53 21 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_21 : Rows 53 21 22 := single (bind c_53_21_0.down (bind c_53_21_1.down (bind c_53_21_2.down (bind c_53_21_3.down (bind c_53_21_4.down c_53_21_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_23_0 : PLift (cut 53 23 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_23_1 : PLift (cut 53 23 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_23_2 : PLift (cut 53 23 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_23_3 : PLift (rest 53 23 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_23 : Rows 53 23 24 := single (bind c_53_23_0.down (bind c_53_23_1.down (bind c_53_23_2.down c_53_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_76 : PLift (many 53 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_76 : Rows 53 76 77 := block c_53_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_16_0 : PLift (cut 54 16 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_16_1 : PLift (cut 54 16 23 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_16_2 : PLift (cut 54 16 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_16_3 : PLift (rest 54 16 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_16 : Rows 54 16 17 := single (bind c_54_16_0.down (bind c_54_16_1.down (bind c_54_16_2.down c_54_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_26_0 : PLift (cut 54 26 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_26_1 : PLift (cut 54 26 21 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_26_2 : PLift (rest 54 26 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_26 : Rows 54 26 27 := single (bind c_54_26_0.down (bind c_54_26_1.down c_54_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_34_0 : PLift (cut 54 34 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_34_1 : PLift (cut 54 34 20 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_34_2 : PLift (rest 54 34 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_34 : Rows 54 34 35 := single (bind c_54_34_0.down (bind c_54_34_1.down c_54_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_36_0 : PLift (cut 54 36 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_36_1 : PLift (cut 54 36 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_36_2 : PLift (cut 54 36 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_36_3 : PLift (rest 54 36 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_36 : Rows 54 36 37 := single (bind c_54_36_0.down (bind c_54_36_1.down (bind c_54_36_2.down c_54_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_77 : PLift (many 54 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_77 : Rows 54 77 78 := block c_54_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_40 : PLift (many 55 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_40 : Rows 55 40 41 := block c_55_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_84 : PLift (many 55 84 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_84 : Rows 55 84 86 := block c_55_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_87_0 : PLift (cut 55 87 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_87_1 : PLift (rest 55 87 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_87 : Rows 55 87 88 := single (bind c_55_87_0.down c_55_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_0 : PLift (cut 56 11 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_1 : PLift (cut 56 11 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_2 : PLift (cut 56 11 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_3 : PLift (cut 56 11 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_4 : PLift (cut 56 11 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_5 : PLift (cut 56 11 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_6 : PLift (cut 56 11 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_7 : PLift (cut 56 11 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_8 : PLift (cut 56 11 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_9 : PLift (cut 56 11 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_10 : PLift (cut 56 11 33 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_11 : PLift (cut 56 11 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_11_12 : PLift (rest 56 11 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_11 : Rows 56 11 12 := single (bind c_56_11_0.down (bind c_56_11_1.down (bind c_56_11_2.down (bind c_56_11_3.down (bind c_56_11_4.down (bind c_56_11_5.down (bind c_56_11_6.down (bind c_56_11_7.down (bind c_56_11_8.down (bind c_56_11_9.down (bind c_56_11_10.down (bind c_56_11_11.down c_56_11_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_40_0 : PLift (cut 56 40 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_40_1 : PLift (cut 56 40 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_40_2 : PLift (cut 56 40 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_40_3 : PLift (cut 56 40 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_40_4 : PLift (cut 56 40 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_40_5 : PLift (cut 56 40 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_40_6 : PLift (rest 56 40 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_40 : Rows 56 40 41 := single (bind c_56_40_0.down (bind c_56_40_1.down (bind c_56_40_2.down (bind c_56_40_3.down (bind c_56_40_4.down (bind c_56_40_5.down c_56_40_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_45 : PLift (many 56 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_45 : Rows 56 45 46 := block c_56_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_0 : PLift (cut 56 75 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_1 : PLift (cut 56 75 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_2 : PLift (cut 56 75 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_3 : PLift (cut 56 75 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_4 : PLift (cut 56 75 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_5 : PLift (cut 56 75 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_6 : PLift (cut 56 75 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_7 : PLift (cut 56 75 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_8 : PLift (cut 56 75 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_9 : PLift (cut 56 75 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_75_10 : PLift (rest 56 75 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_75 : Rows 56 75 76 := single (bind c_56_75_0.down (bind c_56_75_1.down (bind c_56_75_2.down (bind c_56_75_3.down (bind c_56_75_4.down (bind c_56_75_5.down (bind c_56_75_6.down (bind c_56_75_7.down (bind c_56_75_8.down (bind c_56_75_9.down c_56_75_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_109 : PLift (many 56 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_109 : Rows 56 109 110 := block c_56_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_112_0 : PLift (cut 56 112 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_112_1 : PLift (cut 56 112 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_112_2 : PLift (rest 56 112 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_112 : Rows 56 112 113 := single (bind c_56_112_0.down (bind c_56_112_1.down c_56_112_2.down))

end KThree.SupportBatch3
