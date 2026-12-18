import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_31_0 : PLift (cut 45 31 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_31_1 : PLift (cut 45 31 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_31_2 : PLift (cut 45 31 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_31_3 : PLift (cut 45 31 31 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_31_4 : PLift (rest 45 31 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_31 : Rows 45 31 32 := single (bind c_45_31_0.down (bind c_45_31_1.down (bind c_45_31_2.down (bind c_45_31_3.down c_45_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_45 : PLift (many 45 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_45 : Rows 45 45 46 := block c_45_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_57_0 : PLift (cut 45 57 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_57_1 : PLift (cut 45 57 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_57_2 : PLift (rest 45 57 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_57 : Rows 45 57 58 := single (bind c_45_57_0.down (bind c_45_57_1.down c_45_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_67_0 : PLift (cut 45 67 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_67_1 : PLift (cut 45 67 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_67_2 : PLift (rest 45 67 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_67 : Rows 45 67 68 := single (bind c_45_67_0.down (bind c_45_67_1.down c_45_67_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_72_0 : PLift (cut 45 72 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_72_1 : PLift (cut 45 72 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_72_2 : PLift (cut 45 72 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_72_3 : PLift (cut 45 72 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_72_4 : PLift (cut 45 72 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_72_5 : PLift (rest 45 72 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_72 : Rows 45 72 73 := single (bind c_45_72_0.down (bind c_45_72_1.down (bind c_45_72_2.down (bind c_45_72_3.down (bind c_45_72_4.down c_45_72_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_95 : PLift (many 45 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_95 : Rows 45 95 96 := block c_45_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_101 : PLift (many 45 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_101 : Rows 45 101 102 := block c_45_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_103 : PLift (many 45 103 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_103 : Rows 45 103 104 := block c_45_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_104 : PLift (many 45 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_104 : Rows 45 104 105 := block c_45_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_4_0 : PLift (cut 46 4 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_4_1 : PLift (rest 46 4 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_4 : Rows 46 4 5 := single (bind c_46_4_0.down c_46_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_31_0 : PLift (cut 46 31 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_31_1 : PLift (cut 46 31 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_31_2 : PLift (cut 46 31 27 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_31_3 : PLift (cut 46 31 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_31_4 : PLift (rest 46 31 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_31 : Rows 46 31 32 := single (bind c_46_31_0.down (bind c_46_31_1.down (bind c_46_31_2.down (bind c_46_31_3.down c_46_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_103_0 : PLift (cut 46 103 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_103_1 : PLift (rest 46 103 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_103 : Rows 46 103 104 := single (bind c_46_103_0.down c_46_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_107 : PLift (many 46 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_107 : Rows 46 107 108 := block c_46_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_0 : PLift (cut 47 15 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_1 : PLift (cut 47 15 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_2 : PLift (cut 47 15 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_3 : PLift (cut 47 15 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_4 : PLift (cut 47 15 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_5 : PLift (cut 47 15 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_6 : PLift (cut 47 15 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_7 : PLift (cut 47 15 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_8 : PLift (cut 47 15 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_9 : PLift (cut 47 15 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_15_10 : PLift (rest 47 15 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_15 : Rows 47 15 16 := single (bind c_47_15_0.down (bind c_47_15_1.down (bind c_47_15_2.down (bind c_47_15_3.down (bind c_47_15_4.down (bind c_47_15_5.down (bind c_47_15_6.down (bind c_47_15_7.down (bind c_47_15_8.down (bind c_47_15_9.down c_47_15_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_17_0 : PLift (cut 47 17 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_17_1 : PLift (cut 47 17 7 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_17_2 : PLift (cut 47 17 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_17_3 : PLift (cut 47 17 34 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_17_4 : PLift (cut 47 17 39 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_17_5 : PLift (rest 47 17 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_17 : Rows 47 17 18 := single (bind c_47_17_0.down (bind c_47_17_1.down (bind c_47_17_2.down (bind c_47_17_3.down (bind c_47_17_4.down c_47_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_26_0 : PLift (cut 47 26 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_26_1 : PLift (cut 47 26 20 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_26_2 : PLift (rest 47 26 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_26 : Rows 47 26 27 := single (bind c_47_26_0.down (bind c_47_26_1.down c_47_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_61_0 : PLift (cut 47 61 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_61_1 : PLift (rest 47 61 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_61 : Rows 47 61 62 := single (bind c_47_61_0.down c_47_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_76_0 : PLift (cut 47 76 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_76_1 : PLift (cut 47 76 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_76_2 : PLift (rest 47 76 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_76 : Rows 47 76 77 := single (bind c_47_76_0.down (bind c_47_76_1.down c_47_76_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_93 : PLift (many 47 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_93 : Rows 47 93 94 := block c_47_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_0 : PLift (many 48 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_0 : Rows 48 0 1 := block c_48_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_3_0 : PLift (cut 48 3 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_3_1 : PLift (cut 48 3 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_3_2 : PLift (cut 48 3 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_3_3 : PLift (cut 48 3 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_3_4 : PLift (rest 48 3 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_3 : Rows 48 3 4 := single (bind c_48_3_0.down (bind c_48_3_1.down (bind c_48_3_2.down (bind c_48_3_3.down c_48_3_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_0 : PLift (cut 48 13 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_1 : PLift (cut 48 13 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_2 : PLift (cut 48 13 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_3 : PLift (cut 48 13 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_4 : PLift (cut 48 13 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_5 : PLift (cut 48 13 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_6 : PLift (cut 48 13 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_7 : PLift (cut 48 13 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_8 : PLift (cut 48 13 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_13_9 : PLift (rest 48 13 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_13 : Rows 48 13 14 := single (bind c_48_13_0.down (bind c_48_13_1.down (bind c_48_13_2.down (bind c_48_13_3.down (bind c_48_13_4.down (bind c_48_13_5.down (bind c_48_13_6.down (bind c_48_13_7.down (bind c_48_13_8.down c_48_13_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_0 : PLift (cut 48 22 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_1 : PLift (cut 48 22 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_2 : PLift (cut 48 22 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_3 : PLift (cut 48 22 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_4 : PLift (cut 48 22 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_5 : PLift (cut 48 22 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_6 : PLift (cut 48 22 37 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_22_7 : PLift (rest 48 22 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_22 : Rows 48 22 23 := single (bind c_48_22_0.down (bind c_48_22_1.down (bind c_48_22_2.down (bind c_48_22_3.down (bind c_48_22_4.down (bind c_48_22_5.down (bind c_48_22_6.down c_48_22_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_40_0 : PLift (cut 48 40 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_40_1 : PLift (cut 48 40 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_40_2 : PLift (cut 48 40 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_40_3 : PLift (rest 48 40 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_40 : Rows 48 40 41 := single (bind c_48_40_0.down (bind c_48_40_1.down (bind c_48_40_2.down c_48_40_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_60_0 : PLift (cut 48 60 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_60_1 : PLift (cut 48 60 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_60_2 : PLift (cut 48 60 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_60_3 : PLift (rest 48 60 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_60 : Rows 48 60 61 := single (bind c_48_60_0.down (bind c_48_60_1.down (bind c_48_60_2.down c_48_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_81_0 : PLift (cut 48 81 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_81_1 : PLift (rest 48 81 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_81 : Rows 48 81 82 := single (bind c_48_81_0.down c_48_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_86_0 : PLift (cut 48 86 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_86_1 : PLift (rest 48 86 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_86 : Rows 48 86 87 := single (bind c_48_86_0.down c_48_86_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_96_0 : PLift (cut 48 96 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_96_1 : PLift (rest 48 96 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_96 : Rows 48 96 97 := single (bind c_48_96_0.down c_48_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_100_0 : PLift (cut 48 100 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_100_1 : PLift (cut 48 100 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_100_2 : PLift (cut 48 100 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_100_3 : PLift (rest 48 100 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_100 : Rows 48 100 101 := single (bind c_48_100_0.down (bind c_48_100_1.down (bind c_48_100_2.down c_48_100_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_108_0 : PLift (cut 48 108 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_108_1 : PLift (cut 48 108 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_108_2 : PLift (cut 48 108 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_108_3 : PLift (rest 48 108 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_108 : Rows 48 108 109 := single (bind c_48_108_0.down (bind c_48_108_1.down (bind c_48_108_2.down c_48_108_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_55_0 : PLift (cut 49 55 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_55_1 : PLift (cut 49 55 16 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_55_2 : PLift (rest 49 55 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_55 : Rows 49 55 56 := single (bind c_49_55_0.down (bind c_49_55_1.down c_49_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_65 : PLift (many 49 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_65 : Rows 49 65 66 := block c_49_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_7_0 : PLift (cut 50 7 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_7_1 : PLift (cut 50 7 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_7_2 : PLift (cut 50 7 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_7_3 : PLift (rest 50 7 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_7 : Rows 50 7 8 := single (bind c_50_7_0.down (bind c_50_7_1.down (bind c_50_7_2.down c_50_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_35_0 : PLift (cut 50 35 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_35_1 : PLift (cut 50 35 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_35_2 : PLift (rest 50 35 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_35 : Rows 50 35 36 := single (bind c_50_35_0.down (bind c_50_35_1.down c_50_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_41_0 : PLift (cut 50 41 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_41_1 : PLift (cut 50 41 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_41_2 : PLift (rest 50 41 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_41 : Rows 50 41 42 := single (bind c_50_41_0.down (bind c_50_41_1.down c_50_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_45 : PLift (many 50 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_45 : Rows 50 45 46 := block c_50_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_49 : PLift (many 50 49 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_49 : Rows 50 49 51 := block c_50_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_76 : PLift (many 50 76 72 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_76 : Rows 50 76 148 := block c_50_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_2_0 : PLift (cut 51 2 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_2_1 : PLift (cut 51 2 14 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_2_2 : PLift (rest 51 2 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_2 : Rows 51 2 3 := single (bind c_51_2_0.down (bind c_51_2_1.down c_51_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_3_0 : PLift (cut 51 3 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_3_1 : PLift (rest 51 3 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_3 : Rows 51 3 4 := single (bind c_51_3_0.down c_51_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_4 : PLift (many 51 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_4 : Rows 51 4 5 := block c_51_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_29_0 : PLift (cut 51 29 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_29_1 : PLift (rest 51 29 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_29 : Rows 51 29 30 := single (bind c_51_29_0.down c_51_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_62_0 : PLift (cut 51 62 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_62_1 : PLift (rest 51 62 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_62 : Rows 51 62 63 := single (bind c_51_62_0.down c_51_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_64_0 : PLift (cut 51 64 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_64_1 : PLift (cut 51 64 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_64_2 : PLift (cut 51 64 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_64_3 : PLift (rest 51 64 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_64 : Rows 51 64 65 := single (bind c_51_64_0.down (bind c_51_64_1.down (bind c_51_64_2.down c_51_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_89_0 : PLift (cut 51 89 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_89_1 : PLift (rest 51 89 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_89 : Rows 51 89 90 := single (bind c_51_89_0.down c_51_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_28 : PLift (many 52 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_28 : Rows 52 28 29 := block c_52_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_29_0 : PLift (cut 52 29 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_29_1 : PLift (rest 52 29 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_29 : Rows 52 29 30 := single (bind c_52_29_0.down c_52_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_37 : PLift (many 52 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_37 : Rows 52 37 38 := block c_52_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_0 : PLift (cut 52 48 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_1 : PLift (cut 52 48 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_2 : PLift (cut 52 48 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_3 : PLift (cut 52 48 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_4 : PLift (cut 52 48 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_5 : PLift (cut 52 48 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_6 : PLift (cut 52 48 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_48_7 : PLift (rest 52 48 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_48 : Rows 52 48 49 := single (bind c_52_48_0.down (bind c_52_48_1.down (bind c_52_48_2.down (bind c_52_48_3.down (bind c_52_48_4.down (bind c_52_48_5.down (bind c_52_48_6.down c_52_48_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_52_0 : PLift (cut 52 52 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_52_1 : PLift (cut 52 52 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_52_2 : PLift (cut 52 52 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_52_3 : PLift (cut 52 52 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_52_4 : PLift (rest 52 52 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_52 : Rows 52 52 53 := single (bind c_52_52_0.down (bind c_52_52_1.down (bind c_52_52_2.down (bind c_52_52_3.down c_52_52_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_58_0 : PLift (cut 52 58 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_58_1 : PLift (cut 52 58 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_58_2 : PLift (rest 52 58 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_58 : Rows 52 58 59 := single (bind c_52_58_0.down (bind c_52_58_1.down c_52_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_74_0 : PLift (cut 52 74 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_74_1 : PLift (rest 52 74 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_74 : Rows 52 74 75 := single (bind c_52_74_0.down c_52_74_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_7_0 : PLift (cut 53 7 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_7_1 : PLift (rest 53 7 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_7 : Rows 53 7 8 := single (bind c_53_7_0.down c_53_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_25_0 : PLift (cut 53 25 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_25_1 : PLift (cut 53 25 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_25_2 : PLift (cut 53 25 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_25_3 : PLift (rest 53 25 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_25 : Rows 53 25 26 := single (bind c_53_25_0.down (bind c_53_25_1.down (bind c_53_25_2.down c_53_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_27_0 : PLift (cut 53 27 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_27_1 : PLift (cut 53 27 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_27_2 : PLift (cut 53 27 13 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_27_3 : PLift (rest 53 27 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_27 : Rows 53 27 28 := single (bind c_53_27_0.down (bind c_53_27_1.down (bind c_53_27_2.down c_53_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_78 : PLift (many 53 78 74 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_78 : Rows 53 78 152 := block c_53_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_2_0 : PLift (cut 54 2 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_2_1 : PLift (rest 54 2 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_2 : Rows 54 2 3 := single (bind c_54_2_0.down c_54_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_3 : PLift (many 54 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_3 : Rows 54 3 4 := block c_54_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_5_0 : PLift (cut 54 5 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_5_1 : PLift (cut 54 5 27 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_5_2 : PLift (rest 54 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_5 : Rows 54 5 6 := single (bind c_54_5_0.down (bind c_54_5_1.down c_54_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_12_0 : PLift (cut 54 12 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_12_1 : PLift (cut 54 12 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_12_2 : PLift (cut 54 12 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_12_3 : PLift (cut 54 12 24 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_12_4 : PLift (rest 54 12 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_12 : Rows 54 12 13 := single (bind c_54_12_0.down (bind c_54_12_1.down (bind c_54_12_2.down (bind c_54_12_3.down c_54_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_42_0 : PLift (cut 54 42 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_42_1 : PLift (cut 54 42 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_42_2 : PLift (cut 54 42 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_42_3 : PLift (cut 54 42 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_42_4 : PLift (rest 54 42 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_42 : Rows 54 42 43 := single (bind c_54_42_0.down (bind c_54_42_1.down (bind c_54_42_2.down (bind c_54_42_3.down c_54_42_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_47_0 : PLift (cut 54 47 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_47_1 : PLift (cut 54 47 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_47_2 : PLift (cut 54 47 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_47_3 : PLift (cut 54 47 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_47_4 : PLift (cut 54 47 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_47_5 : PLift (rest 54 47 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_47 : Rows 54 47 48 := single (bind c_54_47_0.down (bind c_54_47_1.down (bind c_54_47_2.down (bind c_54_47_3.down (bind c_54_47_4.down c_54_47_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_61_0 : PLift (cut 54 61 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_61_1 : PLift (rest 54 61 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_61 : Rows 54 61 62 := single (bind c_54_61_0.down c_54_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_65_0 : PLift (cut 54 65 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_65_1 : PLift (rest 54 65 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_65 : Rows 54 65 66 := single (bind c_54_65_0.down c_54_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_83_0 : PLift (cut 54 83 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_83_1 : PLift (rest 54 83 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_83 : Rows 54 83 84 := single (bind c_54_83_0.down c_54_83_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_96 : PLift (many 54 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_96 : Rows 54 96 98 := block c_54_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_98 : PLift (many 54 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_98 : Rows 54 98 99 := block c_54_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_7_0 : PLift (cut 55 7 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_7_1 : PLift (rest 55 7 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_7 : Rows 55 7 8 := single (bind c_55_7_0.down c_55_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_0 : PLift (cut 55 9 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_1 : PLift (cut 55 9 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_2 : PLift (cut 55 9 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_3 : PLift (cut 55 9 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_4 : PLift (cut 55 9 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_5 : PLift (cut 55 9 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_6 : PLift (cut 55 9 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_9_7 : PLift (rest 55 9 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_9 : Rows 55 9 10 := single (bind c_55_9_0.down (bind c_55_9_1.down (bind c_55_9_2.down (bind c_55_9_3.down (bind c_55_9_4.down (bind c_55_9_5.down (bind c_55_9_6.down c_55_9_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_0 : PLift (cut 55 11 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_1 : PLift (cut 55 11 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_2 : PLift (cut 55 11 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_3 : PLift (cut 55 11 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_4 : PLift (cut 55 11 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_5 : PLift (cut 55 11 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_6 : PLift (cut 55 11 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_7 : PLift (cut 55 11 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_8 : PLift (cut 55 11 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_9 : PLift (cut 55 11 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_10 : PLift (cut 55 11 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_11 : PLift (cut 55 11 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_12 : PLift (cut 55 11 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_11_13 : PLift (rest 55 11 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_11 : Rows 55 11 12 := single (bind c_55_11_0.down (bind c_55_11_1.down (bind c_55_11_2.down (bind c_55_11_3.down (bind c_55_11_4.down (bind c_55_11_5.down (bind c_55_11_6.down (bind c_55_11_7.down (bind c_55_11_8.down (bind c_55_11_9.down (bind c_55_11_10.down (bind c_55_11_11.down (bind c_55_11_12.down c_55_11_13.down)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_16_0 : PLift (cut 55 16 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_16_1 : PLift (cut 55 16 16 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_16_2 : PLift (rest 55 16 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_16 : Rows 55 16 17 := single (bind c_55_16_0.down (bind c_55_16_1.down c_55_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_0 : PLift (cut 55 45 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_1 : PLift (cut 55 45 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_2 : PLift (cut 55 45 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_3 : PLift (cut 55 45 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_4 : PLift (cut 55 45 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_5 : PLift (cut 55 45 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_6 : PLift (cut 55 45 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_45_7 : PLift (rest 55 45 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_45 : Rows 55 45 46 := single (bind c_55_45_0.down (bind c_55_45_1.down (bind c_55_45_2.down (bind c_55_45_3.down (bind c_55_45_4.down (bind c_55_45_5.down (bind c_55_45_6.down c_55_45_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_57_0 : PLift (cut 55 57 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_57_1 : PLift (rest 55 57 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_57 : Rows 55 57 58 := single (bind c_55_57_0.down c_55_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_63_0 : PLift (cut 55 63 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_63_1 : PLift (cut 55 63 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_63_2 : PLift (cut 55 63 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_63_3 : PLift (cut 55 63 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_63_4 : PLift (cut 55 63 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_63_5 : PLift (cut 55 63 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_63_6 : PLift (rest 55 63 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_63 : Rows 55 63 64 := single (bind c_55_63_0.down (bind c_55_63_1.down (bind c_55_63_2.down (bind c_55_63_3.down (bind c_55_63_4.down (bind c_55_63_5.down c_55_63_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_65_0 : PLift (cut 55 65 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_65_1 : PLift (cut 55 65 15 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_65_2 : PLift (cut 55 65 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_65_3 : PLift (cut 55 65 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_65_4 : PLift (rest 55 65 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_65 : Rows 55 65 66 := single (bind c_55_65_0.down (bind c_55_65_1.down (bind c_55_65_2.down (bind c_55_65_3.down c_55_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_80_0 : PLift (cut 55 80 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_80_1 : PLift (rest 55 80 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_80 : Rows 55 80 81 := single (bind c_55_80_0.down c_55_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_104_0 : PLift (cut 55 104 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_104_1 : PLift (rest 55 104 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_104 : Rows 55 104 105 := single (bind c_55_104_0.down c_55_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_108_0 : PLift (cut 55 108 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_108_1 : PLift (rest 55 108 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_108 : Rows 55 108 109 := single (bind c_55_108_0.down c_55_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_20_0 : PLift (cut 56 20 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_20_1 : PLift (cut 56 20 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_20_2 : PLift (cut 56 20 8 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_20_3 : PLift (cut 56 20 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_20_4 : PLift (cut 56 20 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_20_5 : PLift (cut 56 20 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_20_6 : PLift (rest 56 20 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_20 : Rows 56 20 21 := single (bind c_56_20_0.down (bind c_56_20_1.down (bind c_56_20_2.down (bind c_56_20_3.down (bind c_56_20_4.down (bind c_56_20_5.down c_56_20_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_0 : PLift (cut 56 23 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_1 : PLift (cut 56 23 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_2 : PLift (cut 56 23 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_3 : PLift (cut 56 23 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_4 : PLift (cut 56 23 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_5 : PLift (cut 56 23 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_6 : PLift (cut 56 23 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_7 : PLift (cut 56 23 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_8 : PLift (cut 56 23 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_9 : PLift (cut 56 23 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_10 : PLift (cut 56 23 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_11 : PLift (cut 56 23 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_23_12 : PLift (rest 56 23 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_23 : Rows 56 23 24 := single (bind c_56_23_0.down (bind c_56_23_1.down (bind c_56_23_2.down (bind c_56_23_3.down (bind c_56_23_4.down (bind c_56_23_5.down (bind c_56_23_6.down (bind c_56_23_7.down (bind c_56_23_8.down (bind c_56_23_9.down (bind c_56_23_10.down (bind c_56_23_11.down c_56_23_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_25_0 : PLift (cut 56 25 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_25_1 : PLift (cut 56 25 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_25_2 : PLift (cut 56 25 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_25_3 : PLift (cut 56 25 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_25_4 : PLift (cut 56 25 28 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_25_5 : PLift (rest 56 25 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_25 : Rows 56 25 26 := single (bind c_56_25_0.down (bind c_56_25_1.down (bind c_56_25_2.down (bind c_56_25_3.down (bind c_56_25_4.down c_56_25_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_0 : PLift (cut 56 27 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_1 : PLift (cut 56 27 5 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_2 : PLift (cut 56 27 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_3 : PLift (cut 56 27 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_4 : PLift (cut 56 27 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_5 : PLift (cut 56 27 28 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_6 : PLift (cut 56 27 38 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_27_7 : PLift (rest 56 27 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_27 : Rows 56 27 28 := single (bind c_56_27_0.down (bind c_56_27_1.down (bind c_56_27_2.down (bind c_56_27_3.down (bind c_56_27_4.down (bind c_56_27_5.down (bind c_56_27_6.down c_56_27_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_0 : PLift (cut 56 32 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_1 : PLift (cut 56 32 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_2 : PLift (cut 56 32 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_3 : PLift (cut 56 32 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_4 : PLift (cut 56 32 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_5 : PLift (cut 56 32 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_6 : PLift (cut 56 32 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_32_7 : PLift (rest 56 32 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_32 : Rows 56 32 33 := single (bind c_56_32_0.down (bind c_56_32_1.down (bind c_56_32_2.down (bind c_56_32_3.down (bind c_56_32_4.down (bind c_56_32_5.down (bind c_56_32_6.down c_56_32_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_38_0 : PLift (cut 56 38 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_38_1 : PLift (rest 56 38 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_38 : Rows 56 38 39 := single (bind c_56_38_0.down c_56_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_55_0 : PLift (cut 56 55 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_55_1 : PLift (cut 56 55 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_55_2 : PLift (cut 56 55 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_55_3 : PLift (rest 56 55 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_55 : Rows 56 55 56 := single (bind c_56_55_0.down (bind c_56_55_1.down (bind c_56_55_2.down c_56_55_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_61 : PLift (many 56 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_61 : Rows 56 61 62 := block c_56_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_67_0 : PLift (cut 56 67 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_67_1 : PLift (cut 56 67 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_67_2 : PLift (cut 56 67 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_67_3 : PLift (rest 56 67 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_67 : Rows 56 67 68 := single (bind c_56_67_0.down (bind c_56_67_1.down (bind c_56_67_2.down c_56_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_82 : PLift (many 56 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_82 : Rows 56 82 84 := block c_56_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_93_0 : PLift (cut 56 93 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_93_1 : PLift (rest 56 93 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_93 : Rows 56 93 94 := single (bind c_56_93_0.down c_56_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_100_0 : PLift (cut 56 100 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_100_1 : PLift (cut 56 100 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_100_2 : PLift (rest 56 100 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_100 : Rows 56 100 101 := single (bind c_56_100_0.down (bind c_56_100_1.down c_56_100_2.down))

end KThree.SupportBatch3
