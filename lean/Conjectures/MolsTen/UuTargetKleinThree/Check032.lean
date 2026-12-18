import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_8_0 : PLift (cut 34 8 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_8_1 : PLift (cut 34 8 17 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_8_2 : PLift (rest 34 8 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_8 : Rows 34 8 9 := single (bind c_34_8_0.down (bind c_34_8_1.down c_34_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_40_0 : PLift (cut 34 40 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_40_1 : PLift (cut 34 40 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_40_2 : PLift (rest 34 40 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_40 : Rows 34 40 41 := single (bind c_34_40_0.down (bind c_34_40_1.down c_34_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_83 : PLift (many 34 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_83 : Rows 34 83 84 := block c_34_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_88 : PLift (many 34 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_88 : Rows 34 88 90 := block c_34_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_90_0 : PLift (cut 34 90 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_90_1 : PLift (rest 34 90 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_90 : Rows 34 90 91 := single (bind c_34_90_0.down c_34_90_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_99_0 : PLift (cut 34 99 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_99_1 : PLift (rest 34 99 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_99 : Rows 34 99 100 := single (bind c_34_99_0.down c_34_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_111_0 : PLift (cut 34 111 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_111_1 : PLift (rest 34 111 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_111 : Rows 34 111 112 := single (bind c_34_111_0.down c_34_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_4_0 : PLift (cut 35 4 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_4_1 : PLift (cut 35 4 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_4_2 : PLift (rest 35 4 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_4 : Rows 35 4 5 := single (bind c_35_4_0.down (bind c_35_4_1.down c_35_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_59_0 : PLift (cut 35 59 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_59_1 : PLift (cut 35 59 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_59_2 : PLift (cut 35 59 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_59_3 : PLift (cut 35 59 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_59_4 : PLift (cut 35 59 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_59_5 : PLift (cut 35 59 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_59_6 : PLift (rest 35 59 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_59 : Rows 35 59 60 := single (bind c_35_59_0.down (bind c_35_59_1.down (bind c_35_59_2.down (bind c_35_59_3.down (bind c_35_59_4.down (bind c_35_59_5.down c_35_59_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_0 : PLift (cut 35 70 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_1 : PLift (cut 35 70 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_2 : PLift (cut 35 70 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_3 : PLift (cut 35 70 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_4 : PLift (cut 35 70 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_5 : PLift (cut 35 70 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_6 : PLift (cut 35 70 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_70_7 : PLift (rest 35 70 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_70 : Rows 35 70 71 := single (bind c_35_70_0.down (bind c_35_70_1.down (bind c_35_70_2.down (bind c_35_70_3.down (bind c_35_70_4.down (bind c_35_70_5.down (bind c_35_70_6.down c_35_70_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_86 : PLift (many 35 86 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_86 : Rows 35 86 87 := block c_35_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_0 : PLift (many 36 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_0 : Rows 36 0 1 := block c_36_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_0 : PLift (cut 36 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_1 : PLift (cut 36 13 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_2 : PLift (cut 36 13 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_3 : PLift (cut 36 13 8 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_4 : PLift (cut 36 13 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_5 : PLift (cut 36 13 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_6 : PLift (cut 36 13 37 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_13_7 : PLift (rest 36 13 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_13 : Rows 36 13 14 := single (bind c_36_13_0.down (bind c_36_13_1.down (bind c_36_13_2.down (bind c_36_13_3.down (bind c_36_13_4.down (bind c_36_13_5.down (bind c_36_13_6.down c_36_13_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_16_0 : PLift (cut 36 16 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_16_1 : PLift (cut 36 16 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_16_2 : PLift (cut 36 16 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_16_3 : PLift (cut 36 16 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_16_4 : PLift (cut 36 16 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_16_5 : PLift (cut 36 16 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_16_6 : PLift (rest 36 16 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_16 : Rows 36 16 17 := single (bind c_36_16_0.down (bind c_36_16_1.down (bind c_36_16_2.down (bind c_36_16_3.down (bind c_36_16_4.down (bind c_36_16_5.down c_36_16_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_17_0 : PLift (cut 36 17 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_17_1 : PLift (cut 36 17 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_17_2 : PLift (cut 36 17 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_17_3 : PLift (cut 36 17 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_17_4 : PLift (rest 36 17 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_17 : Rows 36 17 18 := single (bind c_36_17_0.down (bind c_36_17_1.down (bind c_36_17_2.down (bind c_36_17_3.down c_36_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_22_0 : PLift (cut 36 22 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_22_1 : PLift (cut 36 22 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_22_2 : PLift (cut 36 22 19 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_22_3 : PLift (rest 36 22 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_22 : Rows 36 22 23 := single (bind c_36_22_0.down (bind c_36_22_1.down (bind c_36_22_2.down c_36_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_48_0 : PLift (cut 36 48 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_48_1 : PLift (cut 36 48 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_48_2 : PLift (cut 36 48 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_48_3 : PLift (cut 36 48 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_48_4 : PLift (cut 36 48 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_48_5 : PLift (cut 36 48 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_48_6 : PLift (rest 36 48 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_48 : Rows 36 48 49 := single (bind c_36_48_0.down (bind c_36_48_1.down (bind c_36_48_2.down (bind c_36_48_3.down (bind c_36_48_4.down (bind c_36_48_5.down c_36_48_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_75_0 : PLift (cut 36 75 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_75_1 : PLift (cut 36 75 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_75_2 : PLift (cut 36 75 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_75_3 : PLift (rest 36 75 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_75 : Rows 36 75 76 := single (bind c_36_75_0.down (bind c_36_75_1.down (bind c_36_75_2.down c_36_75_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_93 : PLift (many 36 93 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_93 : Rows 36 93 96 := block c_36_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_103_0 : PLift (cut 36 103 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_103_1 : PLift (rest 36 103 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_103 : Rows 36 103 104 := single (bind c_36_103_0.down c_36_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_109 : PLift (many 36 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_109 : Rows 36 109 110 := block c_36_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_19_0 : PLift (cut 37 19 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_19_1 : PLift (cut 37 19 7 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_19_2 : PLift (cut 37 19 23 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_19_3 : PLift (rest 37 19 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_19 : Rows 37 19 20 := single (bind c_37_19_0.down (bind c_37_19_1.down (bind c_37_19_2.down c_37_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_21_0 : PLift (cut 37 21 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_21_1 : PLift (cut 37 21 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_21_2 : PLift (cut 37 21 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_21_3 : PLift (cut 37 21 23 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_21_4 : PLift (rest 37 21 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_21 : Rows 37 21 22 := single (bind c_37_21_0.down (bind c_37_21_1.down (bind c_37_21_2.down (bind c_37_21_3.down c_37_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_33_0 : PLift (cut 37 33 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_33_1 : PLift (cut 37 33 28 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_33_2 : PLift (cut 37 33 41 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_33_3 : PLift (rest 37 33 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_33 : Rows 37 33 34 := single (bind c_37_33_0.down (bind c_37_33_1.down (bind c_37_33_2.down c_37_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_87_0 : PLift (cut 37 87 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_87_1 : PLift (cut 37 87 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_87_2 : PLift (rest 37 87 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_87 : Rows 37 87 88 := single (bind c_37_87_0.down (bind c_37_87_1.down c_37_87_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_0 : PLift (cut 38 15 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_1 : PLift (cut 38 15 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_2 : PLift (cut 38 15 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_3 : PLift (cut 38 15 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_4 : PLift (cut 38 15 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_5 : PLift (cut 38 15 31 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_6 : PLift (cut 38 15 41 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_15_7 : PLift (rest 38 15 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_15 : Rows 38 15 16 := single (bind c_38_15_0.down (bind c_38_15_1.down (bind c_38_15_2.down (bind c_38_15_3.down (bind c_38_15_4.down (bind c_38_15_5.down (bind c_38_15_6.down c_38_15_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_17_0 : PLift (cut 38 17 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_17_1 : PLift (cut 38 17 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_17_2 : PLift (cut 38 17 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_17_3 : PLift (cut 38 17 27 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_17_4 : PLift (cut 38 17 37 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_17_5 : PLift (rest 38 17 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_17 : Rows 38 17 18 := single (bind c_38_17_0.down (bind c_38_17_1.down (bind c_38_17_2.down (bind c_38_17_3.down (bind c_38_17_4.down c_38_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_23_0 : PLift (cut 38 23 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_23_1 : PLift (cut 38 23 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_23_2 : PLift (rest 38 23 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_23 : Rows 38 23 24 := single (bind c_38_23_0.down (bind c_38_23_1.down c_38_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_0 : PLift (cut 38 37 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_1 : PLift (cut 38 37 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_2 : PLift (cut 38 37 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_3 : PLift (cut 38 37 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_4 : PLift (cut 38 37 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_5 : PLift (cut 38 37 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_6 : PLift (cut 38 37 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_7 : PLift (cut 38 37 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_8 : PLift (cut 38 37 34 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_37_9 : PLift (rest 38 37 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_37 : Rows 38 37 38 := single (bind c_38_37_0.down (bind c_38_37_1.down (bind c_38_37_2.down (bind c_38_37_3.down (bind c_38_37_4.down (bind c_38_37_5.down (bind c_38_37_6.down (bind c_38_37_7.down (bind c_38_37_8.down c_38_37_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_0 : PLift (cut 38 49 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_1 : PLift (cut 38 49 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_2 : PLift (cut 38 49 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_3 : PLift (cut 38 49 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_4 : PLift (cut 38 49 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_5 : PLift (cut 38 49 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_6 : PLift (cut 38 49 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_7 : PLift (cut 38 49 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_8 : PLift (cut 38 49 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_49_9 : PLift (rest 38 49 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_49 : Rows 38 49 50 := single (bind c_38_49_0.down (bind c_38_49_1.down (bind c_38_49_2.down (bind c_38_49_3.down (bind c_38_49_4.down (bind c_38_49_5.down (bind c_38_49_6.down (bind c_38_49_7.down (bind c_38_49_8.down c_38_49_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_54_0 : PLift (cut 38 54 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_54_1 : PLift (rest 38 54 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_54 : Rows 38 54 55 := single (bind c_38_54_0.down c_38_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_71_0 : PLift (cut 38 71 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_71_1 : PLift (rest 38 71 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_71 : Rows 38 71 72 := single (bind c_38_71_0.down c_38_71_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_0_0 : PLift (cut 39 0 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_0_1 : PLift (cut 39 0 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_0_2 : PLift (cut 39 0 11 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_0_3 : PLift (cut 39 0 34 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_0_4 : PLift (rest 39 0 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_0 : Rows 39 0 1 := single (bind c_39_0_0.down (bind c_39_0_1.down (bind c_39_0_2.down (bind c_39_0_3.down c_39_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_24_0 : PLift (cut 39 24 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_24_1 : PLift (cut 39 24 25 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_24_2 : PLift (rest 39 24 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_24 : Rows 39 24 25 := single (bind c_39_24_0.down (bind c_39_24_1.down c_39_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_26_0 : PLift (cut 39 26 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_26_1 : PLift (cut 39 26 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_26_2 : PLift (cut 39 26 27 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_26_3 : PLift (cut 39 26 38 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_26_4 : PLift (rest 39 26 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_26 : Rows 39 26 27 := single (bind c_39_26_0.down (bind c_39_26_1.down (bind c_39_26_2.down (bind c_39_26_3.down c_39_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_44_0 : PLift (cut 39 44 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_44_1 : PLift (rest 39 44 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_44 : Rows 39 44 45 := single (bind c_39_44_0.down c_39_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_45 : PLift (many 39 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_45 : Rows 39 45 46 := block c_39_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_57_0 : PLift (cut 39 57 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_57_1 : PLift (rest 39 57 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_57 : Rows 39 57 58 := single (bind c_39_57_0.down c_39_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_67_0 : PLift (cut 39 67 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_67_1 : PLift (rest 39 67 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_67 : Rows 39 67 68 := single (bind c_39_67_0.down c_39_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_5_0 : PLift (cut 40 5 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_5_1 : PLift (rest 40 5 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_5 : Rows 40 5 6 := single (bind c_40_5_0.down c_40_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_7_0 : PLift (cut 40 7 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_7_1 : PLift (rest 40 7 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_7 : Rows 40 7 8 := single (bind c_40_7_0.down c_40_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_15_0 : PLift (cut 40 15 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_15_1 : PLift (cut 40 15 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_15_2 : PLift (cut 40 15 22 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_15_3 : PLift (cut 40 15 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_15_4 : PLift (rest 40 15 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_15 : Rows 40 15 16 := single (bind c_40_15_0.down (bind c_40_15_1.down (bind c_40_15_2.down (bind c_40_15_3.down c_40_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_17_0 : PLift (cut 40 17 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_17_1 : PLift (cut 40 17 26 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_17_2 : PLift (rest 40 17 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_17 : Rows 40 17 18 := single (bind c_40_17_0.down (bind c_40_17_1.down c_40_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_18_0 : PLift (cut 40 18 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_18_1 : PLift (cut 40 18 25 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_18_2 : PLift (cut 40 18 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_18_3 : PLift (rest 40 18 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_18 : Rows 40 18 19 := single (bind c_40_18_0.down (bind c_40_18_1.down (bind c_40_18_2.down c_40_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_22_0 : PLift (cut 40 22 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_22_1 : PLift (cut 40 22 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_22_2 : PLift (cut 40 22 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_22_3 : PLift (rest 40 22 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_22 : Rows 40 22 23 := single (bind c_40_22_0.down (bind c_40_22_1.down (bind c_40_22_2.down c_40_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_52_0 : PLift (cut 40 52 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_52_1 : PLift (rest 40 52 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_52 : Rows 40 52 53 := single (bind c_40_52_0.down c_40_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_65_0 : PLift (cut 40 65 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_65_1 : PLift (cut 40 65 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_65_2 : PLift (cut 40 65 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_65_3 : PLift (cut 40 65 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_65_4 : PLift (cut 40 65 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_65_5 : PLift (cut 40 65 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_65_6 : PLift (rest 40 65 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_65 : Rows 40 65 66 := single (bind c_40_65_0.down (bind c_40_65_1.down (bind c_40_65_2.down (bind c_40_65_3.down (bind c_40_65_4.down (bind c_40_65_5.down c_40_65_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_95_0 : PLift (cut 40 95 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_95_1 : PLift (rest 40 95 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_95 : Rows 40 95 96 := single (bind c_40_95_0.down c_40_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_104 : PLift (many 40 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_104 : Rows 40 104 105 := block c_40_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_109 : PLift (many 40 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_109 : Rows 40 109 110 := block c_40_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_111_0 : PLift (cut 40 111 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_111_1 : PLift (rest 40 111 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_111 : Rows 40 111 112 := single (bind c_40_111_0.down c_40_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_112 : PLift (many 40 112 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_112 : Rows 40 112 113 := block c_40_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_17_0 : PLift (cut 41 17 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_17_1 : PLift (cut 41 17 34 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_17_2 : PLift (rest 41 17 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_17 : Rows 41 17 18 := single (bind c_41_17_0.down (bind c_41_17_1.down c_41_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_20_0 : PLift (cut 41 20 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_20_1 : PLift (cut 41 20 17 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_20_2 : PLift (rest 41 20 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_20 : Rows 41 20 21 := single (bind c_41_20_0.down (bind c_41_20_1.down c_41_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_32_0 : PLift (cut 41 32 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_32_1 : PLift (rest 41 32 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_32 : Rows 41 32 33 := single (bind c_41_32_0.down c_41_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_35_0 : PLift (cut 41 35 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_35_1 : PLift (cut 41 35 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_35_2 : PLift (cut 41 35 26 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_35_3 : PLift (rest 41 35 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_35 : Rows 41 35 36 := single (bind c_41_35_0.down (bind c_41_35_1.down (bind c_41_35_2.down c_41_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_39_0 : PLift (cut 41 39 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_39_1 : PLift (cut 41 39 26 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_39_2 : PLift (rest 41 39 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_39 : Rows 41 39 40 := single (bind c_41_39_0.down (bind c_41_39_1.down c_41_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_53_0 : PLift (cut 41 53 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_53_1 : PLift (cut 41 53 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_53_2 : PLift (rest 41 53 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_53 : Rows 41 53 54 := single (bind c_41_53_0.down (bind c_41_53_1.down c_41_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_61_0 : PLift (cut 41 61 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_61_1 : PLift (cut 41 61 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_61_2 : PLift (cut 41 61 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_61_3 : PLift (cut 41 61 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_61_4 : PLift (rest 41 61 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_61 : Rows 41 61 62 := single (bind c_41_61_0.down (bind c_41_61_1.down (bind c_41_61_2.down (bind c_41_61_3.down c_41_61_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_0 : PLift (cut 41 63 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_1 : PLift (cut 41 63 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_2 : PLift (cut 41 63 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_3 : PLift (cut 41 63 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_4 : PLift (cut 41 63 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_5 : PLift (cut 41 63 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_6 : PLift (cut 41 63 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_63_7 : PLift (rest 41 63 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_63 : Rows 41 63 64 := single (bind c_41_63_0.down (bind c_41_63_1.down (bind c_41_63_2.down (bind c_41_63_3.down (bind c_41_63_4.down (bind c_41_63_5.down (bind c_41_63_6.down c_41_63_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_77 : PLift (many 41 77 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_77 : Rows 41 77 80 := block c_41_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_91 : PLift (many 41 91 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_91 : Rows 41 91 92 := block c_41_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_94 : PLift (many 41 94 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_94 : Rows 41 94 96 := block c_41_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_110 : PLift (many 41 110 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_110 : Rows 41 110 111 := block c_41_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_0_0 : PLift (cut 42 0 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_0_1 : PLift (rest 42 0 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_0 : Rows 42 0 1 := single (bind c_42_0_0.down c_42_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_15_0 : PLift (cut 42 15 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_15_1 : PLift (cut 42 15 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_15_2 : PLift (rest 42 15 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_15 : Rows 42 15 16 := single (bind c_42_15_0.down (bind c_42_15_1.down c_42_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_36_0 : PLift (cut 42 36 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_36_1 : PLift (cut 42 36 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_36_2 : PLift (cut 42 36 25 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_36_3 : PLift (cut 42 36 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_36_4 : PLift (rest 42 36 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_36 : Rows 42 36 37 := single (bind c_42_36_0.down (bind c_42_36_1.down (bind c_42_36_2.down (bind c_42_36_3.down c_42_36_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_53_0 : PLift (cut 42 53 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_53_1 : PLift (cut 42 53 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_53_2 : PLift (rest 42 53 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_53 : Rows 42 53 54 := single (bind c_42_53_0.down (bind c_42_53_1.down c_42_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_89 : PLift (many 42 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_89 : Rows 42 89 90 := block c_42_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_98_0 : PLift (cut 42 98 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_98_1 : PLift (rest 42 98 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_98 : Rows 42 98 99 := single (bind c_42_98_0.down c_42_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_115 : PLift (many 42 115 37 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_115 : Rows 42 115 152 := block c_42_115.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_2_0 : PLift (cut 43 2 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_2_1 : PLift (cut 43 2 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_2_2 : PLift (cut 43 2 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_2_3 : PLift (rest 43 2 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_2 : Rows 43 2 3 := single (bind c_43_2_0.down (bind c_43_2_1.down (bind c_43_2_2.down c_43_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_38_0 : PLift (cut 43 38 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_38_1 : PLift (cut 43 38 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_38_2 : PLift (cut 43 38 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_38_3 : PLift (cut 43 38 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_38_4 : PLift (cut 43 38 30 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_38_5 : PLift (rest 43 38 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_38 : Rows 43 38 39 := single (bind c_43_38_0.down (bind c_43_38_1.down (bind c_43_38_2.down (bind c_43_38_3.down (bind c_43_38_4.down c_43_38_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_40_0 : PLift (cut 43 40 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_40_1 : PLift (cut 43 40 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_40_2 : PLift (cut 43 40 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_40_3 : PLift (cut 43 40 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_40_4 : PLift (cut 43 40 30 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_40_5 : PLift (rest 43 40 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_40 : Rows 43 40 41 := single (bind c_43_40_0.down (bind c_43_40_1.down (bind c_43_40_2.down (bind c_43_40_3.down (bind c_43_40_4.down c_43_40_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_65_0 : PLift (cut 43 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_65_1 : PLift (cut 43 65 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_65_2 : PLift (cut 43 65 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_65_3 : PLift (cut 43 65 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_65_4 : PLift (rest 43 65 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_65 : Rows 43 65 66 := single (bind c_43_65_0.down (bind c_43_65_1.down (bind c_43_65_2.down (bind c_43_65_3.down c_43_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_68_0 : PLift (cut 43 68 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_68_1 : PLift (cut 43 68 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_68_2 : PLift (cut 43 68 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_68_3 : PLift (cut 43 68 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_68_4 : PLift (cut 43 68 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_68_5 : PLift (rest 43 68 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_68 : Rows 43 68 69 := single (bind c_43_68_0.down (bind c_43_68_1.down (bind c_43_68_2.down (bind c_43_68_3.down (bind c_43_68_4.down c_43_68_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_87 : PLift (many 43 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_87 : Rows 43 87 89 := block c_43_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_104_0 : PLift (cut 43 104 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_104_1 : PLift (cut 43 104 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_104_2 : PLift (rest 43 104 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_104 : Rows 43 104 105 := single (bind c_43_104_0.down (bind c_43_104_1.down c_43_104_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_106 : PLift (many 43 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_106 : Rows 43 106 107 := block c_43_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_110_0 : PLift (cut 43 110 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_110_1 : PLift (rest 43 110 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_110 : Rows 43 110 111 := single (bind c_43_110_0.down c_43_110_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_114_0 : PLift (cut 43 114 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_114_1 : PLift (rest 43 114 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_114 : Rows 43 114 115 := single (bind c_43_114_0.down c_43_114_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_31 : PLift (many 44 31 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_31 : Rows 44 31 33 := block c_44_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_44_0 : PLift (cut 44 44 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_44_1 : PLift (cut 44 44 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_44_2 : PLift (cut 44 44 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_44_3 : PLift (rest 44 44 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_44 : Rows 44 44 45 := single (bind c_44_44_0.down (bind c_44_44_1.down (bind c_44_44_2.down c_44_44_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_51 : PLift (many 44 51 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_51 : Rows 44 51 53 := block c_44_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_76 : PLift (many 44 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_76 : Rows 44 76 77 := block c_44_76.down

end KThree.SupportBatch3
