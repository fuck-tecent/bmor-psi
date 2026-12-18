import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_3 : PLift (many 45 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_3 : Rows 45 3 4 := block c_45_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_59_0 : PLift (cut 45 59 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_59_1 : PLift (cut 45 59 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_59_2 : PLift (rest 45 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_59 : Rows 45 59 60 := single (bind c_45_59_0.down (bind c_45_59_1.down c_45_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_60_0 : PLift (cut 45 60 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_60_1 : PLift (rest 45 60 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_60 : Rows 45 60 61 := single (bind c_45_60_0.down c_45_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_82 : PLift (many 45 82 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_82 : Rows 45 82 83 := block c_45_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_85 : PLift (many 45 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_85 : Rows 45 85 86 := block c_45_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_0_0 : PLift (cut 46 0 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_0_1 : PLift (rest 46 0 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_0 : Rows 46 0 1 := single (bind c_46_0_0.down c_46_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_5_0 : PLift (cut 46 5 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_5_1 : PLift (rest 46 5 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_5 : Rows 46 5 6 := single (bind c_46_5_0.down c_46_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_13 : PLift (many 46 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_13 : Rows 46 13 14 := block c_46_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_14_0 : PLift (cut 46 14 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_14_1 : PLift (cut 46 14 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_14_2 : PLift (cut 46 14 26 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_14_3 : PLift (rest 46 14 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_14 : Rows 46 14 15 := single (bind c_46_14_0.down (bind c_46_14_1.down (bind c_46_14_2.down c_46_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_26_0 : PLift (cut 46 26 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_26_1 : PLift (rest 46 26 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_26 : Rows 46 26 27 := single (bind c_46_26_0.down c_46_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_46_0 : PLift (cut 46 46 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_46_1 : PLift (rest 46 46 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_46 : Rows 46 46 47 := single (bind c_46_46_0.down c_46_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_57 : PLift (many 46 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_57 : Rows 46 57 58 := block c_46_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_60_0 : PLift (cut 46 60 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_60_1 : PLift (rest 46 60 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_60 : Rows 46 60 61 := single (bind c_46_60_0.down c_46_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_80 : PLift (many 46 80 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_80 : Rows 46 80 81 := block c_46_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_98_0 : PLift (cut 46 98 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_98_1 : PLift (rest 46 98 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_98 : Rows 46 98 99 := single (bind c_46_98_0.down c_46_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_109 : PLift (many 46 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_109 : Rows 46 109 110 := block c_46_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_3_0 : PLift (cut 47 3 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_3_1 : PLift (cut 47 3 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_3_2 : PLift (cut 47 3 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_3_3 : PLift (cut 47 3 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_3_4 : PLift (rest 47 3 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_3 : Rows 47 3 4 := single (bind c_47_3_0.down (bind c_47_3_1.down (bind c_47_3_2.down (bind c_47_3_3.down c_47_3_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_4_0 : PLift (cut 47 4 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_4_1 : PLift (cut 47 4 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_4_2 : PLift (cut 47 4 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_4_3 : PLift (cut 47 4 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_4_4 : PLift (rest 47 4 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_4 : Rows 47 4 5 := single (bind c_47_4_0.down (bind c_47_4_1.down (bind c_47_4_2.down (bind c_47_4_3.down c_47_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_0 : PLift (cut 47 23 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_1 : PLift (cut 47 23 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_2 : PLift (cut 47 23 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_3 : PLift (cut 47 23 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_4 : PLift (cut 47 23 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_5 : PLift (cut 47 23 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_6 : PLift (cut 47 23 33 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_7 : PLift (cut 47 23 43 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_23_8 : PLift (rest 47 23 50 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_23 : Rows 47 23 24 := single (bind c_47_23_0.down (bind c_47_23_1.down (bind c_47_23_2.down (bind c_47_23_3.down (bind c_47_23_4.down (bind c_47_23_5.down (bind c_47_23_6.down (bind c_47_23_7.down c_47_23_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_0 : PLift (cut 47 25 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_1 : PLift (cut 47 25 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_2 : PLift (cut 47 25 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_3 : PLift (cut 47 25 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_4 : PLift (cut 47 25 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_5 : PLift (cut 47 25 33 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_6 : PLift (cut 47 25 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_7 : PLift (cut 47 25 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_8 : PLift (cut 47 25 40 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_9 : PLift (cut 47 25 42 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_25_10 : PLift (rest 47 25 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_25 : Rows 47 25 26 := single (bind c_47_25_0.down (bind c_47_25_1.down (bind c_47_25_2.down (bind c_47_25_3.down (bind c_47_25_4.down (bind c_47_25_5.down (bind c_47_25_6.down (bind c_47_25_7.down (bind c_47_25_8.down (bind c_47_25_9.down c_47_25_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_27_0 : PLift (cut 47 27 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_27_1 : PLift (cut 47 27 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_27_2 : PLift (cut 47 27 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_27_3 : PLift (cut 47 27 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_27_4 : PLift (cut 47 27 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_27_5 : PLift (cut 47 27 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_27_6 : PLift (rest 47 27 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_27 : Rows 47 27 28 := single (bind c_47_27_0.down (bind c_47_27_1.down (bind c_47_27_2.down (bind c_47_27_3.down (bind c_47_27_4.down (bind c_47_27_5.down c_47_27_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_0 : PLift (cut 47 57 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_1 : PLift (cut 47 57 2 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_2 : PLift (cut 47 57 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_3 : PLift (cut 47 57 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_4 : PLift (cut 47 57 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_5 : PLift (cut 47 57 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_6 : PLift (cut 47 57 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_57_7 : PLift (rest 47 57 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_57 : Rows 47 57 58 := single (bind c_47_57_0.down (bind c_47_57_1.down (bind c_47_57_2.down (bind c_47_57_3.down (bind c_47_57_4.down (bind c_47_57_5.down (bind c_47_57_6.down c_47_57_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_95_0 : PLift (cut 47 95 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_95_1 : PLift (cut 47 95 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_95_2 : PLift (rest 47 95 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_95 : Rows 47 95 96 := single (bind c_47_95_0.down (bind c_47_95_1.down c_47_95_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_108_0 : PLift (cut 47 108 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_108_1 : PLift (cut 47 108 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_108_2 : PLift (cut 47 108 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_108_3 : PLift (rest 47 108 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_108 : Rows 47 108 109 := single (bind c_47_108_0.down (bind c_47_108_1.down (bind c_47_108_2.down c_47_108_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_111_0 : PLift (cut 47 111 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_111_1 : PLift (cut 47 111 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_111_2 : PLift (rest 47 111 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_111 : Rows 47 111 112 := single (bind c_47_111_0.down (bind c_47_111_1.down c_47_111_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_4_0 : PLift (cut 48 4 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_4_1 : PLift (cut 48 4 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_4_2 : PLift (cut 48 4 20 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_4_3 : PLift (rest 48 4 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_4 : Rows 48 4 5 := single (bind c_48_4_0.down (bind c_48_4_1.down (bind c_48_4_2.down c_48_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_0 : PLift (cut 48 21 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_1 : PLift (cut 48 21 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_2 : PLift (cut 48 21 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_3 : PLift (cut 48 21 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_4 : PLift (cut 48 21 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_5 : PLift (cut 48 21 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_6 : PLift (cut 48 21 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_21_7 : PLift (rest 48 21 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_21 : Rows 48 21 22 := single (bind c_48_21_0.down (bind c_48_21_1.down (bind c_48_21_2.down (bind c_48_21_3.down (bind c_48_21_4.down (bind c_48_21_5.down (bind c_48_21_6.down c_48_21_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_0 : PLift (cut 48 27 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_1 : PLift (cut 48 27 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_2 : PLift (cut 48 27 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_3 : PLift (cut 48 27 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_4 : PLift (cut 48 27 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_5 : PLift (cut 48 27 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_6 : PLift (cut 48 27 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_7 : PLift (cut 48 27 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_27_8 : PLift (rest 48 27 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_27 : Rows 48 27 28 := single (bind c_48_27_0.down (bind c_48_27_1.down (bind c_48_27_2.down (bind c_48_27_3.down (bind c_48_27_4.down (bind c_48_27_5.down (bind c_48_27_6.down (bind c_48_27_7.down c_48_27_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_0 : PLift (cut 48 37 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_1 : PLift (cut 48 37 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_2 : PLift (cut 48 37 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_3 : PLift (cut 48 37 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_4 : PLift (cut 48 37 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_5 : PLift (cut 48 37 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_6 : PLift (cut 48 37 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_7 : PLift (cut 48 37 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_8 : PLift (cut 48 37 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_9 : PLift (cut 48 37 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_10 : PLift (cut 48 37 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_11 : PLift (cut 48 37 33 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_12 : PLift (cut 48 37 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_13 : PLift (cut 48 37 42 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_37_14 : PLift (rest 48 37 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_37 : Rows 48 37 38 := single (bind c_48_37_0.down (bind c_48_37_1.down (bind c_48_37_2.down (bind c_48_37_3.down (bind c_48_37_4.down (bind c_48_37_5.down (bind c_48_37_6.down (bind c_48_37_7.down (bind c_48_37_8.down (bind c_48_37_9.down (bind c_48_37_10.down (bind c_48_37_11.down (bind c_48_37_12.down (bind c_48_37_13.down c_48_37_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_44 : PLift (many 48 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_44 : Rows 48 44 45 := block c_48_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_54_0 : PLift (cut 48 54 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_54_1 : PLift (cut 48 54 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_54_2 : PLift (cut 48 54 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_54_3 : PLift (cut 48 54 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_54_4 : PLift (cut 48 54 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_54_5 : PLift (rest 48 54 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_54 : Rows 48 54 55 := single (bind c_48_54_0.down (bind c_48_54_1.down (bind c_48_54_2.down (bind c_48_54_3.down (bind c_48_54_4.down c_48_54_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_59_0 : PLift (cut 48 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_59_1 : PLift (cut 48 59 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_59_2 : PLift (cut 48 59 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_59_3 : PLift (cut 48 59 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_59_4 : PLift (cut 48 59 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_59_5 : PLift (rest 48 59 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_59 : Rows 48 59 60 := single (bind c_48_59_0.down (bind c_48_59_1.down (bind c_48_59_2.down (bind c_48_59_3.down (bind c_48_59_4.down c_48_59_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_90_0 : PLift (cut 48 90 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_90_1 : PLift (cut 48 90 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_90_2 : PLift (cut 48 90 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_90_3 : PLift (cut 48 90 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_90_4 : PLift (cut 48 90 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_90_5 : PLift (cut 48 90 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_90_6 : PLift (rest 48 90 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_90 : Rows 48 90 91 := single (bind c_48_90_0.down (bind c_48_90_1.down (bind c_48_90_2.down (bind c_48_90_3.down (bind c_48_90_4.down (bind c_48_90_5.down c_48_90_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_109_0 : PLift (cut 48 109 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_109_1 : PLift (rest 48 109 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_109 : Rows 48 109 110 := single (bind c_48_109_0.down c_48_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_112_0 : PLift (cut 48 112 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_112_1 : PLift (rest 48 112 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_112 : Rows 48 112 113 := single (bind c_48_112_0.down c_48_112_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_113_0 : PLift (cut 48 113 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_113_1 : PLift (rest 48 113 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_113 : Rows 48 113 114 := single (bind c_48_113_0.down c_48_113_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_114 : PLift (many 48 114 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_114 : Rows 48 114 152 := block c_48_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_2_0 : PLift (cut 49 2 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_2_1 : PLift (rest 49 2 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_2 : Rows 49 2 3 := single (bind c_49_2_0.down c_49_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_7_0 : PLift (cut 49 7 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_7_1 : PLift (cut 49 7 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_7_2 : PLift (cut 49 7 17 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_7_3 : PLift (cut 49 7 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_7_4 : PLift (rest 49 7 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_7 : Rows 49 7 8 := single (bind c_49_7_0.down (bind c_49_7_1.down (bind c_49_7_2.down (bind c_49_7_3.down c_49_7_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_20_0 : PLift (cut 49 20 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_20_1 : PLift (cut 49 20 18 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_20_2 : PLift (rest 49 20 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_20 : Rows 49 20 21 := single (bind c_49_20_0.down (bind c_49_20_1.down c_49_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_26_0 : PLift (cut 49 26 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_26_1 : PLift (cut 49 26 21 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_26_2 : PLift (rest 49 26 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_26 : Rows 49 26 27 := single (bind c_49_26_0.down (bind c_49_26_1.down c_49_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_27_0 : PLift (cut 49 27 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_27_1 : PLift (cut 49 27 10 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_27_2 : PLift (cut 49 27 37 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_27_3 : PLift (cut 49 27 48 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_27_4 : PLift (rest 49 27 50 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_27 : Rows 49 27 28 := single (bind c_49_27_0.down (bind c_49_27_1.down (bind c_49_27_2.down (bind c_49_27_3.down c_49_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_42_0 : PLift (cut 49 42 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_42_1 : PLift (cut 49 42 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_42_2 : PLift (rest 49 42 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_42 : Rows 49 42 43 := single (bind c_49_42_0.down (bind c_49_42_1.down c_49_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_49_0 : PLift (cut 49 49 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_49_1 : PLift (rest 49 49 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_49 : Rows 49 49 50 := single (bind c_49_49_0.down c_49_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_77 : PLift (many 49 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_77 : Rows 49 77 78 := block c_49_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_79 : PLift (many 49 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_79 : Rows 49 79 81 := block c_49_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_103_0 : PLift (cut 49 103 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_103_1 : PLift (rest 49 103 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_103 : Rows 49 103 104 := single (bind c_49_103_0.down c_49_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_110 : PLift (many 49 110 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_110 : Rows 49 110 111 := block c_49_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_113 : PLift (many 49 113 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_113 : Rows 49 113 114 := block c_49_113.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_114 : PLift (many 49 114 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_114 : Rows 49 114 115 := block c_49_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_43 : PLift (many 50 43 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_43 : Rows 50 43 45 := block c_50_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_46_0 : PLift (cut 50 46 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_46_1 : PLift (rest 50 46 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_46 : Rows 50 46 47 := single (bind c_50_46_0.down c_50_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_48 : PLift (many 50 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_48 : Rows 50 48 49 := block c_50_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_14_0 : PLift (cut 51 14 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_14_1 : PLift (rest 51 14 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_14 : Rows 51 14 15 := single (bind c_51_14_0.down c_51_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_19_0 : PLift (cut 51 19 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_19_1 : PLift (cut 51 19 14 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_19_2 : PLift (rest 51 19 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_19 : Rows 51 19 20 := single (bind c_51_19_0.down (bind c_51_19_1.down c_51_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_26_0 : PLift (cut 51 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_26_1 : PLift (cut 51 26 10 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_26_2 : PLift (cut 51 26 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_26_3 : PLift (cut 51 26 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_26_4 : PLift (rest 51 26 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_26 : Rows 51 26 27 := single (bind c_51_26_0.down (bind c_51_26_1.down (bind c_51_26_2.down (bind c_51_26_3.down c_51_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_93 : PLift (many 51 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_93 : Rows 51 93 94 := block c_51_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_4 : PLift (many 52 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_4 : Rows 52 4 5 := block c_52_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_17_0 : PLift (cut 52 17 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_17_1 : PLift (cut 52 17 26 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_17_2 : PLift (cut 52 17 42 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_17_3 : PLift (rest 52 17 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_17 : Rows 52 17 18 := single (bind c_52_17_0.down (bind c_52_17_1.down (bind c_52_17_2.down c_52_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_24_0 : PLift (cut 52 24 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_24_1 : PLift (cut 52 24 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_24_2 : PLift (cut 52 24 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_24_3 : PLift (cut 52 24 25 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_24_4 : PLift (rest 52 24 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_24 : Rows 52 24 25 := single (bind c_52_24_0.down (bind c_52_24_1.down (bind c_52_24_2.down (bind c_52_24_3.down c_52_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_31_0 : PLift (cut 52 31 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_31_1 : PLift (cut 52 31 23 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_31_2 : PLift (rest 52 31 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_31 : Rows 52 31 32 := single (bind c_52_31_0.down (bind c_52_31_1.down c_52_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_36_0 : PLift (cut 52 36 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_36_1 : PLift (rest 52 36 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_36 : Rows 52 36 37 := single (bind c_52_36_0.down c_52_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_65_0 : PLift (cut 52 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_65_1 : PLift (cut 52 65 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_65_2 : PLift (cut 52 65 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_65_3 : PLift (cut 52 65 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_65_4 : PLift (rest 52 65 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_65 : Rows 52 65 66 := single (bind c_52_65_0.down (bind c_52_65_1.down (bind c_52_65_2.down (bind c_52_65_3.down c_52_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_72_0 : PLift (cut 52 72 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_72_1 : PLift (cut 52 72 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_72_2 : PLift (cut 52 72 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_72_3 : PLift (rest 52 72 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_72 : Rows 52 72 73 := single (bind c_52_72_0.down (bind c_52_72_1.down (bind c_52_72_2.down c_52_72_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_99 : PLift (many 52 99 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_99 : Rows 52 99 101 := block c_52_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_6_0 : PLift (cut 53 6 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_6_1 : PLift (cut 53 6 11 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_6_2 : PLift (rest 53 6 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_6 : Rows 53 6 7 := single (bind c_53_6_0.down (bind c_53_6_1.down c_53_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_19_0 : PLift (cut 53 19 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_19_1 : PLift (cut 53 19 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_19_2 : PLift (cut 53 19 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_19_3 : PLift (cut 53 19 21 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_19_4 : PLift (cut 53 19 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_19_5 : PLift (rest 53 19 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_19 : Rows 53 19 20 := single (bind c_53_19_0.down (bind c_53_19_1.down (bind c_53_19_2.down (bind c_53_19_3.down (bind c_53_19_4.down c_53_19_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_38_0 : PLift (cut 53 38 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_38_1 : PLift (cut 53 38 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_38_2 : PLift (cut 53 38 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_38_3 : PLift (cut 53 38 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_38_4 : PLift (rest 53 38 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_38 : Rows 53 38 39 := single (bind c_53_38_0.down (bind c_53_38_1.down (bind c_53_38_2.down (bind c_53_38_3.down c_53_38_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_47 : PLift (many 53 47 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_47 : Rows 53 47 49 := block c_53_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_67 : PLift (many 53 67 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_67 : Rows 53 67 68 := block c_53_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_6_0 : PLift (cut 54 6 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_6_1 : PLift (cut 54 6 8 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_6_2 : PLift (rest 54 6 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_6 : Rows 54 6 7 := single (bind c_54_6_0.down (bind c_54_6_1.down c_54_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_23_0 : PLift (cut 54 23 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_23_1 : PLift (cut 54 23 17 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_23_2 : PLift (cut 54 23 32 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_23_3 : PLift (rest 54 23 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_23 : Rows 54 23 24 := single (bind c_54_23_0.down (bind c_54_23_1.down (bind c_54_23_2.down c_54_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_24_0 : PLift (cut 54 24 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_24_1 : PLift (cut 54 24 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_24_2 : PLift (cut 54 24 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_24_3 : PLift (cut 54 24 35 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_24_4 : PLift (rest 54 24 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_24 : Rows 54 24 25 := single (bind c_54_24_0.down (bind c_54_24_1.down (bind c_54_24_2.down (bind c_54_24_3.down c_54_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_31_0 : PLift (cut 54 31 0 44 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_31_1 : PLift (rest 54 31 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_31 : Rows 54 31 32 := single (bind c_54_31_0.down c_54_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_32_0 : PLift (cut 54 32 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_32_1 : PLift (cut 54 32 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_32_2 : PLift (cut 54 32 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_32_3 : PLift (cut 54 32 34 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_32_4 : PLift (rest 54 32 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_32 : Rows 54 32 33 := single (bind c_54_32_0.down (bind c_54_32_1.down (bind c_54_32_2.down (bind c_54_32_3.down c_54_32_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_49_0 : PLift (cut 54 49 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_49_1 : PLift (rest 54 49 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_49 : Rows 54 49 50 := single (bind c_54_49_0.down c_54_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_51 : PLift (many 54 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_51 : Rows 54 51 52 := block c_54_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_72_0 : PLift (cut 54 72 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_72_1 : PLift (cut 54 72 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_72_2 : PLift (rest 54 72 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_72 : Rows 54 72 73 := single (bind c_54_72_0.down (bind c_54_72_1.down c_54_72_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_0 : PLift (cut 55 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_1 : PLift (cut 55 26 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_2 : PLift (cut 55 26 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_3 : PLift (cut 55 26 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_4 : PLift (cut 55 26 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_5 : PLift (cut 55 26 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_6 : PLift (cut 55 26 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_7 : PLift (cut 55 26 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_8 : PLift (cut 55 26 42 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_26_9 : PLift (rest 55 26 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_26 : Rows 55 26 27 := single (bind c_55_26_0.down (bind c_55_26_1.down (bind c_55_26_2.down (bind c_55_26_3.down (bind c_55_26_4.down (bind c_55_26_5.down (bind c_55_26_6.down (bind c_55_26_7.down (bind c_55_26_8.down c_55_26_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_0 : PLift (cut 55 29 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_1 : PLift (cut 55 29 7 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_2 : PLift (cut 55 29 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_3 : PLift (cut 55 29 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_4 : PLift (cut 55 29 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_5 : PLift (cut 55 29 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_6 : PLift (cut 55 29 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_7 : PLift (cut 55 29 42 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_29_8 : PLift (rest 55 29 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_29 : Rows 55 29 30 := single (bind c_55_29_0.down (bind c_55_29_1.down (bind c_55_29_2.down (bind c_55_29_3.down (bind c_55_29_4.down (bind c_55_29_5.down (bind c_55_29_6.down (bind c_55_29_7.down c_55_29_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_59_0 : PLift (cut 55 59 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_59_1 : PLift (cut 55 59 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_59_2 : PLift (rest 55 59 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_59 : Rows 55 59 60 := single (bind c_55_59_0.down (bind c_55_59_1.down c_55_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_81_0 : PLift (cut 55 81 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_81_1 : PLift (rest 55 81 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_81 : Rows 55 81 82 := single (bind c_55_81_0.down c_55_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_93 : PLift (many 55 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_93 : Rows 55 93 94 := block c_55_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_102_0 : PLift (cut 55 102 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_102_1 : PLift (cut 55 102 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_102_2 : PLift (cut 55 102 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_102_3 : PLift (rest 55 102 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_102 : Rows 55 102 103 := single (bind c_55_102_0.down (bind c_55_102_1.down (bind c_55_102_2.down c_55_102_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_109_0 : PLift (cut 55 109 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_109_1 : PLift (cut 55 109 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_109_2 : PLift (rest 55 109 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_109 : Rows 55 109 110 := single (bind c_55_109_0.down (bind c_55_109_1.down c_55_109_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_21_0 : PLift (cut 56 21 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_21_1 : PLift (rest 56 21 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_21 : Rows 56 21 22 := single (bind c_56_21_0.down c_56_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_0 : PLift (cut 56 22 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_1 : PLift (cut 56 22 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_2 : PLift (cut 56 22 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_3 : PLift (cut 56 22 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_4 : PLift (cut 56 22 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_5 : PLift (cut 56 22 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_6 : PLift (cut 56 22 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_7 : PLift (cut 56 22 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_8 : PLift (cut 56 22 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_9 : PLift (cut 56 22 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_10 : PLift (cut 56 22 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_11 : PLift (cut 56 22 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_22_12 : PLift (rest 56 22 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_22 : Rows 56 22 23 := single (bind c_56_22_0.down (bind c_56_22_1.down (bind c_56_22_2.down (bind c_56_22_3.down (bind c_56_22_4.down (bind c_56_22_5.down (bind c_56_22_6.down (bind c_56_22_7.down (bind c_56_22_8.down (bind c_56_22_9.down (bind c_56_22_10.down (bind c_56_22_11.down c_56_22_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_53_0 : PLift (cut 56 53 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_53_1 : PLift (cut 56 53 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_53_2 : PLift (rest 56 53 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_53 : Rows 56 53 54 := single (bind c_56_53_0.down (bind c_56_53_1.down c_56_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_73_0 : PLift (cut 56 73 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_73_1 : PLift (cut 56 73 11 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_73_2 : PLift (rest 56 73 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_73 : Rows 56 73 74 := single (bind c_56_73_0.down (bind c_56_73_1.down c_56_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_91_0 : PLift (cut 56 91 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_91_1 : PLift (cut 56 91 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_91_2 : PLift (rest 56 91 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_91 : Rows 56 91 92 := single (bind c_56_91_0.down (bind c_56_91_1.down c_56_91_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_107_0 : PLift (cut 56 107 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_107_1 : PLift (rest 56 107 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_107 : Rows 56 107 108 := single (bind c_56_107_0.down c_56_107_1.down)

end KThree.SupportBatch3
