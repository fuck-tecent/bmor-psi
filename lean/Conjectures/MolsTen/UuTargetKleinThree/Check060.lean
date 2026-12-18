import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_7_0 : PLift (cut 57 7 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_7_1 : PLift (rest 57 7 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_7 : Rows 57 7 8 := single (bind c_57_7_0.down c_57_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_20_0 : PLift (cut 57 20 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_20_1 : PLift (cut 57 20 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_20_2 : PLift (cut 57 20 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_20_3 : PLift (cut 57 20 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_20_4 : PLift (cut 57 20 33 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_20_5 : PLift (cut 57 20 42 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_20_6 : PLift (rest 57 20 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_20 : Rows 57 20 21 := single (bind c_57_20_0.down (bind c_57_20_1.down (bind c_57_20_2.down (bind c_57_20_3.down (bind c_57_20_4.down (bind c_57_20_5.down c_57_20_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_48_0 : PLift (cut 57 48 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_48_1 : PLift (cut 57 48 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_48_2 : PLift (cut 57 48 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_48_3 : PLift (rest 57 48 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_48 : Rows 57 48 49 := single (bind c_57_48_0.down (bind c_57_48_1.down (bind c_57_48_2.down c_57_48_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_49_0 : PLift (cut 57 49 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_49_1 : PLift (rest 57 49 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_49 : Rows 57 49 50 := single (bind c_57_49_0.down c_57_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_51_0 : PLift (cut 57 51 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_51_1 : PLift (rest 57 51 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_51 : Rows 57 51 52 := single (bind c_57_51_0.down c_57_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_102_0 : PLift (cut 57 102 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_102_1 : PLift (rest 57 102 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_102 : Rows 57 102 103 := single (bind c_57_102_0.down c_57_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_14 : PLift (many 58 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_14 : Rows 58 14 15 := block c_58_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_31_0 : PLift (cut 58 31 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_31_1 : PLift (cut 58 31 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_31_2 : PLift (cut 58 31 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_31_3 : PLift (cut 58 31 35 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_31_4 : PLift (rest 58 31 52 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_31 : Rows 58 31 32 := single (bind c_58_31_0.down (bind c_58_31_1.down (bind c_58_31_2.down (bind c_58_31_3.down c_58_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_0 : PLift (cut 58 33 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_1 : PLift (cut 58 33 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_2 : PLift (cut 58 33 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_3 : PLift (cut 58 33 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_4 : PLift (cut 58 33 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_5 : PLift (cut 58 33 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_6 : PLift (cut 58 33 36 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_7 : PLift (cut 58 33 40 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_8 : PLift (cut 58 33 46 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_33_9 : PLift (rest 58 33 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_33 : Rows 58 33 34 := single (bind c_58_33_0.down (bind c_58_33_1.down (bind c_58_33_2.down (bind c_58_33_3.down (bind c_58_33_4.down (bind c_58_33_5.down (bind c_58_33_6.down (bind c_58_33_7.down (bind c_58_33_8.down c_58_33_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_34_0 : PLift (cut 58 34 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_34_1 : PLift (cut 58 34 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_34_2 : PLift (cut 58 34 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_34_3 : PLift (rest 58 34 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_34 : Rows 58 34 35 := single (bind c_58_34_0.down (bind c_58_34_1.down (bind c_58_34_2.down c_58_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_54_0 : PLift (cut 58 54 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_54_1 : PLift (cut 58 54 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_54_2 : PLift (cut 58 54 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_54_3 : PLift (rest 58 54 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_54 : Rows 58 54 55 := single (bind c_58_54_0.down (bind c_58_54_1.down (bind c_58_54_2.down c_58_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_58_0 : PLift (cut 58 58 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_58_1 : PLift (rest 58 58 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_58 : Rows 58 58 59 := single (bind c_58_58_0.down c_58_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_79_0 : PLift (cut 58 79 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_79_1 : PLift (cut 58 79 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_79_2 : PLift (rest 58 79 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_79 : Rows 58 79 80 := single (bind c_58_79_0.down (bind c_58_79_1.down c_58_79_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_88 : PLift (many 58 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_88 : Rows 58 88 89 := block c_58_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_101 : PLift (many 58 101 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_101 : Rows 58 101 104 := block c_58_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_106_0 : PLift (cut 58 106 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_106_1 : PLift (rest 58 106 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_106 : Rows 58 106 107 := single (bind c_58_106_0.down c_58_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_1_0 : PLift (cut 59 1 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_1_1 : PLift (rest 59 1 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_1 : Rows 59 1 2 := single (bind c_59_1_0.down c_59_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_4_0 : PLift (cut 59 4 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_4_1 : PLift (cut 59 4 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_4_2 : PLift (rest 59 4 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_4 : Rows 59 4 5 := single (bind c_59_4_0.down (bind c_59_4_1.down c_59_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_7 : PLift (many 59 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_7 : Rows 59 7 8 := block c_59_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_34_0 : PLift (cut 59 34 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_34_1 : PLift (cut 59 34 8 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_34_2 : PLift (rest 59 34 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_34 : Rows 59 34 35 := single (bind c_59_34_0.down (bind c_59_34_1.down c_59_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_70_0 : PLift (cut 59 70 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_70_1 : PLift (cut 59 70 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_70_2 : PLift (rest 59 70 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_70 : Rows 59 70 71 := single (bind c_59_70_0.down (bind c_59_70_1.down c_59_70_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_6_0 : PLift (cut 60 6 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_6_1 : PLift (cut 60 6 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_6_2 : PLift (rest 60 6 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_6 : Rows 60 6 7 := single (bind c_60_6_0.down (bind c_60_6_1.down c_60_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_17_0 : PLift (cut 60 17 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_17_1 : PLift (cut 60 17 12 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_17_2 : PLift (cut 60 17 33 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_17_3 : PLift (rest 60 17 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_17 : Rows 60 17 18 := single (bind c_60_17_0.down (bind c_60_17_1.down (bind c_60_17_2.down c_60_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_37_0 : PLift (cut 60 37 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_37_1 : PLift (rest 60 37 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_37 : Rows 60 37 38 := single (bind c_60_37_0.down c_60_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_49_0 : PLift (cut 60 49 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_49_1 : PLift (cut 60 49 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_49_2 : PLift (rest 60 49 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_49 : Rows 60 49 50 := single (bind c_60_49_0.down (bind c_60_49_1.down c_60_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_50_0 : PLift (cut 60 50 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_50_1 : PLift (cut 60 50 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_50_2 : PLift (cut 60 50 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_50_3 : PLift (rest 60 50 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_50 : Rows 60 50 51 := single (bind c_60_50_0.down (bind c_60_50_1.down (bind c_60_50_2.down c_60_50_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_88 : PLift (many 60 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_88 : Rows 60 88 90 := block c_60_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_96_0 : PLift (cut 60 96 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_96_1 : PLift (cut 60 96 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_96_2 : PLift (rest 60 96 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_96 : Rows 60 96 97 := single (bind c_60_96_0.down (bind c_60_96_1.down c_60_96_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_1_0 : PLift (cut 61 1 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_1_1 : PLift (cut 61 1 17 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_1_2 : PLift (rest 61 1 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_1 : Rows 61 1 2 := single (bind c_61_1_0.down (bind c_61_1_1.down c_61_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_0 : PLift (cut 61 22 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_1 : PLift (cut 61 22 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_2 : PLift (cut 61 22 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_3 : PLift (cut 61 22 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_4 : PLift (cut 61 22 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_5 : PLift (cut 61 22 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_6 : PLift (cut 61 22 32 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_7 : PLift (cut 61 22 38 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_22_8 : PLift (rest 61 22 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_22 : Rows 61 22 23 := single (bind c_61_22_0.down (bind c_61_22_1.down (bind c_61_22_2.down (bind c_61_22_3.down (bind c_61_22_4.down (bind c_61_22_5.down (bind c_61_22_6.down (bind c_61_22_7.down c_61_22_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_52_0 : PLift (cut 61 52 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_52_1 : PLift (cut 61 52 9 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_52_2 : PLift (rest 61 52 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_52 : Rows 61 52 53 := single (bind c_61_52_0.down (bind c_61_52_1.down c_61_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_84 : PLift (many 61 84 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_84 : Rows 61 84 86 := block c_61_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_91 : PLift (many 61 91 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_91 : Rows 61 91 92 := block c_61_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_106_0 : PLift (cut 61 106 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_106_1 : PLift (rest 61 106 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_106 : Rows 61 106 107 := single (bind c_61_106_0.down c_61_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_116_0 : PLift (cut 61 116 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_116_1 : PLift (cut 61 116 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_116_2 : PLift (rest 61 116 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_116 : Rows 61 116 117 := single (bind c_61_116_0.down (bind c_61_116_1.down c_61_116_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_0 : PLift (many 62 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_0 : Rows 62 0 1 := block c_62_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_1_0 : PLift (cut 62 1 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_1_1 : PLift (rest 62 1 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_1 : Rows 62 1 2 := single (bind c_62_1_0.down c_62_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_16 : PLift (many 62 16 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_16 : Rows 62 16 17 := block c_62_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_28_0 : PLift (cut 63 28 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_28_1 : PLift (cut 63 28 18 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_28_2 : PLift (rest 63 28 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_28 : Rows 63 28 29 := single (bind c_63_28_0.down (bind c_63_28_1.down c_63_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_57_0 : PLift (cut 63 57 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_57_1 : PLift (rest 63 57 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_57 : Rows 63 57 58 := single (bind c_63_57_0.down c_63_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_60_0 : PLift (cut 63 60 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_60_1 : PLift (cut 63 60 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_60_2 : PLift (cut 63 60 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_60_3 : PLift (cut 63 60 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_60_4 : PLift (rest 63 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_60 : Rows 63 60 61 := single (bind c_63_60_0.down (bind c_63_60_1.down (bind c_63_60_2.down (bind c_63_60_3.down c_63_60_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_72_0 : PLift (cut 63 72 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_72_1 : PLift (cut 63 72 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_72_2 : PLift (cut 63 72 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_72_3 : PLift (rest 63 72 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_72 : Rows 63 72 73 := single (bind c_63_72_0.down (bind c_63_72_1.down (bind c_63_72_2.down c_63_72_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_77 : PLift (many 63 77 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_77 : Rows 63 77 79 := block c_63_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_106 : PLift (many 63 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_106 : Rows 63 106 107 := block c_63_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_17_0 : PLift (cut 64 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_17_1 : PLift (cut 64 17 13 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_17_2 : PLift (cut 64 17 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_17_3 : PLift (rest 64 17 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_17 : Rows 64 17 18 := single (bind c_64_17_0.down (bind c_64_17_1.down (bind c_64_17_2.down c_64_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_24_0 : PLift (cut 64 24 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_24_1 : PLift (cut 64 24 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_24_2 : PLift (cut 64 24 20 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_24_3 : PLift (cut 64 24 35 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_24_4 : PLift (cut 64 24 39 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_24_5 : PLift (cut 64 24 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_24_6 : PLift (rest 64 24 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_24 : Rows 64 24 25 := single (bind c_64_24_0.down (bind c_64_24_1.down (bind c_64_24_2.down (bind c_64_24_3.down (bind c_64_24_4.down (bind c_64_24_5.down c_64_24_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_25_0 : PLift (cut 64 25 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_25_1 : PLift (cut 64 25 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_25_2 : PLift (cut 64 25 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_25_3 : PLift (cut 64 25 26 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_25_4 : PLift (cut 64 25 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_25_5 : PLift (cut 64 25 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_25_6 : PLift (rest 64 25 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_25 : Rows 64 25 26 := single (bind c_64_25_0.down (bind c_64_25_1.down (bind c_64_25_2.down (bind c_64_25_3.down (bind c_64_25_4.down (bind c_64_25_5.down c_64_25_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_31_0 : PLift (cut 64 31 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_31_1 : PLift (rest 64 31 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_31 : Rows 64 31 32 := single (bind c_64_31_0.down c_64_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_32 : PLift (many 64 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_32 : Rows 64 32 33 := block c_64_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_33_0 : PLift (cut 64 33 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_33_1 : PLift (cut 64 33 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_33_2 : PLift (rest 64 33 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_33 : Rows 64 33 34 := single (bind c_64_33_0.down (bind c_64_33_1.down c_64_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_34_0 : PLift (cut 64 34 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_34_1 : PLift (cut 64 34 18 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_34_2 : PLift (rest 64 34 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_34 : Rows 64 34 35 := single (bind c_64_34_0.down (bind c_64_34_1.down c_64_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_54_0 : PLift (cut 64 54 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_54_1 : PLift (cut 64 54 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_54_2 : PLift (rest 64 54 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_54 : Rows 64 54 55 := single (bind c_64_54_0.down (bind c_64_54_1.down c_64_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_56_0 : PLift (cut 64 56 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_56_1 : PLift (rest 64 56 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_56 : Rows 64 56 57 := single (bind c_64_56_0.down c_64_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_63_0 : PLift (cut 64 63 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_63_1 : PLift (rest 64 63 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_63 : Rows 64 63 64 := single (bind c_64_63_0.down c_64_63_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_77_0 : PLift (cut 64 77 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_77_1 : PLift (rest 64 77 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_77 : Rows 64 77 78 := single (bind c_64_77_0.down c_64_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_80 : PLift (many 64 80 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_80 : Rows 64 80 81 := block c_64_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_87_0 : PLift (cut 64 87 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_87_1 : PLift (rest 64 87 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_87 : Rows 64 87 88 := single (bind c_64_87_0.down c_64_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_89 : PLift (many 64 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_89 : Rows 64 89 90 := block c_64_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_111 : PLift (many 64 111 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_111 : Rows 64 111 112 := block c_64_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_19_0 : PLift (cut 65 19 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_19_1 : PLift (cut 65 19 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_19_2 : PLift (cut 65 19 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_19_3 : PLift (cut 65 19 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_19_4 : PLift (cut 65 19 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_19_5 : PLift (rest 65 19 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_19 : Rows 65 19 20 := single (bind c_65_19_0.down (bind c_65_19_1.down (bind c_65_19_2.down (bind c_65_19_3.down (bind c_65_19_4.down c_65_19_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_25_0 : PLift (cut 65 25 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_25_1 : PLift (cut 65 25 5 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_25_2 : PLift (cut 65 25 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_25_3 : PLift (cut 65 25 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_25_4 : PLift (rest 65 25 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_25 : Rows 65 25 26 := single (bind c_65_25_0.down (bind c_65_25_1.down (bind c_65_25_2.down (bind c_65_25_3.down c_65_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_51_0 : PLift (cut 65 51 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_51_1 : PLift (cut 65 51 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_51_2 : PLift (cut 65 51 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_51_3 : PLift (rest 65 51 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_51 : Rows 65 51 52 := single (bind c_65_51_0.down (bind c_65_51_1.down (bind c_65_51_2.down c_65_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_68_0 : PLift (cut 65 68 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_68_1 : PLift (rest 65 68 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_68 : Rows 65 68 69 := single (bind c_65_68_0.down c_65_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_11 : PLift (many 66 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_11 : Rows 66 11 12 := block c_66_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_12 : PLift (many 66 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_12 : Rows 66 12 13 := block c_66_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_84_0 : PLift (cut 66 84 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_84_1 : PLift (rest 66 84 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_84 : Rows 66 84 85 := single (bind c_66_84_0.down c_66_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_106 : PLift (many 66 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_106 : Rows 66 106 107 := block c_66_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_13_0 : PLift (cut 67 13 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_13_1 : PLift (cut 67 13 8 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_13_2 : PLift (cut 67 13 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_13_3 : PLift (cut 67 13 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_13_4 : PLift (rest 67 13 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_13 : Rows 67 13 14 := single (bind c_67_13_0.down (bind c_67_13_1.down (bind c_67_13_2.down (bind c_67_13_3.down c_67_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_14_0 : PLift (cut 67 14 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_14_1 : PLift (rest 67 14 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_14 : Rows 67 14 15 := single (bind c_67_14_0.down c_67_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_23_0 : PLift (cut 67 23 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_23_1 : PLift (cut 67 23 14 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_23_2 : PLift (rest 67 23 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_23 : Rows 67 23 24 := single (bind c_67_23_0.down (bind c_67_23_1.down c_67_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_39 : PLift (many 67 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_39 : Rows 67 39 40 := block c_67_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_51_0 : PLift (cut 67 51 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_51_1 : PLift (cut 67 51 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_51_2 : PLift (rest 67 51 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_51 : Rows 67 51 52 := single (bind c_67_51_0.down (bind c_67_51_1.down c_67_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_57_0 : PLift (cut 67 57 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_57_1 : PLift (rest 67 57 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_57 : Rows 67 57 58 := single (bind c_67_57_0.down c_67_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_66_0 : PLift (cut 67 66 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_66_1 : PLift (cut 67 66 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_66_2 : PLift (cut 67 66 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_66_3 : PLift (rest 67 66 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_66 : Rows 67 66 67 := single (bind c_67_66_0.down (bind c_67_66_1.down (bind c_67_66_2.down c_67_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_69 : PLift (many 67 69 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_69 : Rows 67 69 70 := block c_67_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_75_0 : PLift (cut 67 75 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_75_1 : PLift (cut 67 75 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_75_2 : PLift (rest 67 75 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_75 : Rows 67 75 76 := single (bind c_67_75_0.down (bind c_67_75_1.down c_67_75_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_101_0 : PLift (cut 67 101 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_101_1 : PLift (rest 67 101 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_101 : Rows 67 101 102 := single (bind c_67_101_0.down c_67_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_102 : PLift (many 67 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_102 : Rows 67 102 103 := block c_67_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_111_0 : PLift (cut 67 111 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_111_1 : PLift (rest 67 111 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_111 : Rows 67 111 112 := single (bind c_67_111_0.down c_67_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_9_0 : PLift (cut 68 9 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_9_1 : PLift (rest 68 9 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_9 : Rows 68 9 10 := single (bind c_68_9_0.down c_68_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_13_0 : PLift (cut 68 13 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_13_1 : PLift (cut 68 13 21 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_13_2 : PLift (rest 68 13 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_13 : Rows 68 13 14 := single (bind c_68_13_0.down (bind c_68_13_1.down c_68_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_16_0 : PLift (cut 68 16 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_16_1 : PLift (cut 68 16 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_16_2 : PLift (cut 68 16 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_16_3 : PLift (cut 68 16 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_16_4 : PLift (rest 68 16 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_16 : Rows 68 16 17 := single (bind c_68_16_0.down (bind c_68_16_1.down (bind c_68_16_2.down (bind c_68_16_3.down c_68_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_19_0 : PLift (cut 68 19 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_19_1 : PLift (rest 68 19 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_19 : Rows 68 19 20 := single (bind c_68_19_0.down c_68_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_24_0 : PLift (cut 68 24 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_24_1 : PLift (cut 68 24 10 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_24_2 : PLift (cut 68 24 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_24_3 : PLift (cut 68 24 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_24_4 : PLift (rest 68 24 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_24 : Rows 68 24 25 := single (bind c_68_24_0.down (bind c_68_24_1.down (bind c_68_24_2.down (bind c_68_24_3.down c_68_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_26_0 : PLift (cut 68 26 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_26_1 : PLift (cut 68 26 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_26_2 : PLift (cut 68 26 27 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_26_3 : PLift (rest 68 26 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_26 : Rows 68 26 27 := single (bind c_68_26_0.down (bind c_68_26_1.down (bind c_68_26_2.down c_68_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_38 : PLift (many 68 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_38 : Rows 68 38 39 := block c_68_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_51_0 : PLift (cut 68 51 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_51_1 : PLift (cut 68 51 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_51_2 : PLift (cut 68 51 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_51_3 : PLift (rest 68 51 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_51 : Rows 68 51 52 := single (bind c_68_51_0.down (bind c_68_51_1.down (bind c_68_51_2.down c_68_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_55_0 : PLift (cut 68 55 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_55_1 : PLift (rest 68 55 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_55 : Rows 68 55 56 := single (bind c_68_55_0.down c_68_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_58 : PLift (many 68 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_58 : Rows 68 58 59 := block c_68_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_89 : PLift (many 68 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_89 : Rows 68 89 90 := block c_68_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_90 : PLift (many 68 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_90 : Rows 68 90 91 := block c_68_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_100 : PLift (many 68 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_100 : Rows 68 100 101 := block c_68_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_111 : PLift (many 68 111 37 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_111 : Rows 68 111 148 := block c_68_111.down

end KThree.SupportBatch3
