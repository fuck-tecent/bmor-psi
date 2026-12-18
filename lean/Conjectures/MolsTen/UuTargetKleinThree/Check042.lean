import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_18_0 : PLift (cut 45 18 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_18_1 : PLift (cut 45 18 25 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_18_2 : PLift (rest 45 18 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_18 : Rows 45 18 19 := single (bind c_45_18_0.down (bind c_45_18_1.down c_45_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_29_0 : PLift (cut 45 29 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_29_1 : PLift (cut 45 29 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_29_2 : PLift (cut 45 29 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_29_3 : PLift (cut 45 29 25 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_29_4 : PLift (cut 45 29 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_29_5 : PLift (rest 45 29 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_29 : Rows 45 29 30 := single (bind c_45_29_0.down (bind c_45_29_1.down (bind c_45_29_2.down (bind c_45_29_3.down (bind c_45_29_4.down c_45_29_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_41_0 : PLift (cut 45 41 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_41_1 : PLift (cut 45 41 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_41_2 : PLift (cut 45 41 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_41_3 : PLift (cut 45 41 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_41_4 : PLift (cut 45 41 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_41_5 : PLift (rest 45 41 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_41 : Rows 45 41 42 := single (bind c_45_41_0.down (bind c_45_41_1.down (bind c_45_41_2.down (bind c_45_41_3.down (bind c_45_41_4.down c_45_41_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_49 : PLift (many 45 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_49 : Rows 45 49 50 := block c_45_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_76_0 : PLift (cut 45 76 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_76_1 : PLift (rest 45 76 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_76 : Rows 45 76 77 := single (bind c_45_76_0.down c_45_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_105 : PLift (many 45 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_105 : Rows 45 105 106 := block c_45_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_25_0 : PLift (cut 46 25 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_25_1 : PLift (cut 46 25 29 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_25_2 : PLift (rest 46 25 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_25 : Rows 46 25 26 := single (bind c_46_25_0.down (bind c_46_25_1.down c_46_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_29_0 : PLift (cut 46 29 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_29_1 : PLift (cut 46 29 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_29_2 : PLift (cut 46 29 29 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_29_3 : PLift (rest 46 29 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_29 : Rows 46 29 30 := single (bind c_46_29_0.down (bind c_46_29_1.down (bind c_46_29_2.down c_46_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_39_0 : PLift (cut 46 39 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_39_1 : PLift (rest 46 39 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_39 : Rows 46 39 40 := single (bind c_46_39_0.down c_46_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_43 : PLift (many 46 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_43 : Rows 46 43 44 := block c_46_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_58_0 : PLift (cut 46 58 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_58_1 : PLift (cut 46 58 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_58_2 : PLift (cut 46 58 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_58_3 : PLift (cut 46 58 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_58_4 : PLift (cut 46 58 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_58_5 : PLift (rest 46 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_58 : Rows 46 58 59 := single (bind c_46_58_0.down (bind c_46_58_1.down (bind c_46_58_2.down (bind c_46_58_3.down (bind c_46_58_4.down c_46_58_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_89_0 : PLift (cut 46 89 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_89_1 : PLift (rest 46 89 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_89 : Rows 46 89 90 := single (bind c_46_89_0.down c_46_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_102 : PLift (many 46 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_102 : Rows 46 102 103 := block c_46_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_13_0 : PLift (cut 47 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_13_1 : PLift (cut 47 13 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_13_2 : PLift (cut 47 13 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_13_3 : PLift (cut 47 13 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_13_4 : PLift (cut 47 13 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_13_5 : PLift (cut 47 13 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_13_6 : PLift (rest 47 13 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_13 : Rows 47 13 14 := single (bind c_47_13_0.down (bind c_47_13_1.down (bind c_47_13_2.down (bind c_47_13_3.down (bind c_47_13_4.down (bind c_47_13_5.down c_47_13_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_22_0 : PLift (cut 47 22 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_22_1 : PLift (cut 47 22 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_22_2 : PLift (cut 47 22 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_22_3 : PLift (cut 47 22 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_22_4 : PLift (cut 47 22 29 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_22_5 : PLift (cut 47 22 39 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_22_6 : PLift (rest 47 22 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_22 : Rows 47 22 23 := single (bind c_47_22_0.down (bind c_47_22_1.down (bind c_47_22_2.down (bind c_47_22_3.down (bind c_47_22_4.down (bind c_47_22_5.down c_47_22_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_0 : PLift (cut 47 28 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_1 : PLift (cut 47 28 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_2 : PLift (cut 47 28 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_3 : PLift (cut 47 28 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_4 : PLift (cut 47 28 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_5 : PLift (cut 47 28 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_6 : PLift (cut 47 28 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_7 : PLift (cut 47 28 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_8 : PLift (cut 47 28 28 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_9 : PLift (cut 47 28 34 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_10 : PLift (cut 47 28 36 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_11 : PLift (cut 47 28 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_28_12 : PLift (rest 47 28 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_28 : Rows 47 28 29 := single (bind c_47_28_0.down (bind c_47_28_1.down (bind c_47_28_2.down (bind c_47_28_3.down (bind c_47_28_4.down (bind c_47_28_5.down (bind c_47_28_6.down (bind c_47_28_7.down (bind c_47_28_8.down (bind c_47_28_9.down (bind c_47_28_10.down (bind c_47_28_11.down c_47_28_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_0 : PLift (cut 47 51 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_1 : PLift (cut 47 51 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_2 : PLift (cut 47 51 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_3 : PLift (cut 47 51 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_4 : PLift (cut 47 51 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_5 : PLift (cut 47 51 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_6 : PLift (cut 47 51 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_51_7 : PLift (rest 47 51 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_51 : Rows 47 51 52 := single (bind c_47_51_0.down (bind c_47_51_1.down (bind c_47_51_2.down (bind c_47_51_3.down (bind c_47_51_4.down (bind c_47_51_5.down (bind c_47_51_6.down c_47_51_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_67_0 : PLift (cut 47 67 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_67_1 : PLift (cut 47 67 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_67_2 : PLift (cut 47 67 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_67_3 : PLift (rest 47 67 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_67 : Rows 47 67 68 := single (bind c_47_67_0.down (bind c_47_67_1.down (bind c_47_67_2.down c_47_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_75_0 : PLift (cut 47 75 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_75_1 : PLift (cut 47 75 5 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_75_2 : PLift (cut 47 75 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_75_3 : PLift (cut 47 75 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_75_4 : PLift (cut 47 75 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_75_5 : PLift (rest 47 75 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_75 : Rows 47 75 76 := single (bind c_47_75_0.down (bind c_47_75_1.down (bind c_47_75_2.down (bind c_47_75_3.down (bind c_47_75_4.down c_47_75_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_100_0 : PLift (cut 47 100 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_100_1 : PLift (cut 47 100 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_100_2 : PLift (rest 47 100 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_100 : Rows 47 100 101 := single (bind c_47_100_0.down (bind c_47_100_1.down c_47_100_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_109_0 : PLift (cut 47 109 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_109_1 : PLift (cut 47 109 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_109_2 : PLift (cut 47 109 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_109_3 : PLift (rest 47 109 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_109 : Rows 47 109 110 := single (bind c_47_109_0.down (bind c_47_109_1.down (bind c_47_109_2.down c_47_109_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_0 : PLift (cut 48 17 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_1 : PLift (cut 48 17 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_2 : PLift (cut 48 17 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_3 : PLift (cut 48 17 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_4 : PLift (cut 48 17 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_5 : PLift (cut 48 17 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_6 : PLift (cut 48 17 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_7 : PLift (cut 48 17 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_8 : PLift (cut 48 17 34 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_9 : PLift (cut 48 17 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_17_10 : PLift (rest 48 17 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_17 : Rows 48 17 18 := single (bind c_48_17_0.down (bind c_48_17_1.down (bind c_48_17_2.down (bind c_48_17_3.down (bind c_48_17_4.down (bind c_48_17_5.down (bind c_48_17_6.down (bind c_48_17_7.down (bind c_48_17_8.down (bind c_48_17_9.down c_48_17_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_0 : PLift (cut 48 28 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_1 : PLift (cut 48 28 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_2 : PLift (cut 48 28 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_3 : PLift (cut 48 28 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_4 : PLift (cut 48 28 29 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_5 : PLift (cut 48 28 36 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_6 : PLift (cut 48 28 48 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_28_7 : PLift (rest 48 28 50 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_28 : Rows 48 28 29 := single (bind c_48_28_0.down (bind c_48_28_1.down (bind c_48_28_2.down (bind c_48_28_3.down (bind c_48_28_4.down (bind c_48_28_5.down (bind c_48_28_6.down c_48_28_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_31_0 : PLift (cut 48 31 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_31_1 : PLift (rest 48 31 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_31 : Rows 48 31 32 := single (bind c_48_31_0.down c_48_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_0 : PLift (cut 48 33 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_1 : PLift (cut 48 33 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_2 : PLift (cut 48 33 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_3 : PLift (cut 48 33 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_4 : PLift (cut 48 33 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_5 : PLift (cut 48 33 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_6 : PLift (cut 48 33 32 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_7 : PLift (cut 48 33 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_33_8 : PLift (rest 48 33 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_33 : Rows 48 33 34 := single (bind c_48_33_0.down (bind c_48_33_1.down (bind c_48_33_2.down (bind c_48_33_3.down (bind c_48_33_4.down (bind c_48_33_5.down (bind c_48_33_6.down (bind c_48_33_7.down c_48_33_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_46_0 : PLift (cut 48 46 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_46_1 : PLift (cut 48 46 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_46_2 : PLift (cut 48 46 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_46_3 : PLift (cut 48 46 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_46_4 : PLift (rest 48 46 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_46 : Rows 48 46 47 := single (bind c_48_46_0.down (bind c_48_46_1.down (bind c_48_46_2.down (bind c_48_46_3.down c_48_46_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_57_0 : PLift (cut 48 57 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_57_1 : PLift (cut 48 57 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_57_2 : PLift (rest 48 57 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_57 : Rows 48 57 58 := single (bind c_48_57_0.down (bind c_48_57_1.down c_48_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_69_0 : PLift (cut 48 69 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_69_1 : PLift (rest 48 69 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_69 : Rows 48 69 70 := single (bind c_48_69_0.down c_48_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_70_0 : PLift (cut 48 70 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_70_1 : PLift (cut 48 70 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_70_2 : PLift (cut 48 70 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_70_3 : PLift (rest 48 70 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_70 : Rows 48 70 71 := single (bind c_48_70_0.down (bind c_48_70_1.down (bind c_48_70_2.down c_48_70_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_73_0 : PLift (cut 48 73 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_73_1 : PLift (cut 48 73 13 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_73_2 : PLift (rest 48 73 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_73 : Rows 48 73 74 := single (bind c_48_73_0.down (bind c_48_73_1.down c_48_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_101_0 : PLift (cut 48 101 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_101_1 : PLift (cut 48 101 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_101_2 : PLift (rest 48 101 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_101 : Rows 48 101 102 := single (bind c_48_101_0.down (bind c_48_101_1.down c_48_101_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_14 : PLift (many 49 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_14 : Rows 49 14 15 := block c_49_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_52_0 : PLift (cut 49 52 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_52_1 : PLift (cut 49 52 12 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_52_2 : PLift (rest 49 52 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_52 : Rows 49 52 53 := single (bind c_49_52_0.down (bind c_49_52_1.down c_49_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_63_0 : PLift (cut 49 63 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_63_1 : PLift (cut 49 63 15 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_63_2 : PLift (cut 49 63 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_63_3 : PLift (cut 49 63 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_63_4 : PLift (rest 49 63 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_63 : Rows 49 63 64 := single (bind c_49_63_0.down (bind c_49_63_1.down (bind c_49_63_2.down (bind c_49_63_3.down c_49_63_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_86 : PLift (many 49 86 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_86 : Rows 49 86 88 := block c_49_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_98 : PLift (many 49 98 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_98 : Rows 49 98 100 := block c_49_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_12 : PLift (many 50 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_12 : Rows 50 12 13 := block c_50_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_13_0 : PLift (cut 50 13 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_13_1 : PLift (rest 50 13 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_13 : Rows 50 13 14 := single (bind c_50_13_0.down c_50_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_42_0 : PLift (cut 50 42 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_42_1 : PLift (rest 50 42 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_42 : Rows 50 42 43 := single (bind c_50_42_0.down c_50_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_75_0 : PLift (cut 50 75 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_75_1 : PLift (cut 50 75 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_75_2 : PLift (cut 50 75 4 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_75_3 : PLift (rest 50 75 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_75 : Rows 50 75 76 := single (bind c_50_75_0.down (bind c_50_75_1.down (bind c_50_75_2.down c_50_75_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_11_0 : PLift (cut 51 11 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_11_1 : PLift (cut 51 11 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_11_2 : PLift (cut 51 11 27 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_11_3 : PLift (rest 51 11 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_11 : Rows 51 11 12 := single (bind c_51_11_0.down (bind c_51_11_1.down (bind c_51_11_2.down c_51_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_22_0 : PLift (cut 51 22 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_22_1 : PLift (cut 51 22 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_22_2 : PLift (cut 51 22 33 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_22_3 : PLift (rest 51 22 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_22 : Rows 51 22 23 := single (bind c_51_22_0.down (bind c_51_22_1.down (bind c_51_22_2.down c_51_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_40 : PLift (many 51 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_40 : Rows 51 40 41 := block c_51_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_41_0 : PLift (cut 51 41 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_41_1 : PLift (rest 51 41 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_41 : Rows 51 41 42 := single (bind c_51_41_0.down c_51_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_45_0 : PLift (cut 51 45 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_45_1 : PLift (rest 51 45 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_45 : Rows 51 45 46 := single (bind c_51_45_0.down c_51_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_60 : PLift (many 51 60 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_60 : Rows 51 60 61 := block c_51_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_92_0 : PLift (cut 51 92 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_92_1 : PLift (rest 51 92 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_92 : Rows 51 92 93 := single (bind c_51_92_0.down c_51_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_98 : PLift (many 51 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_98 : Rows 51 98 99 := block c_51_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_101 : PLift (many 51 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_101 : Rows 51 101 102 := block c_51_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_108_0 : PLift (cut 51 108 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_108_1 : PLift (rest 51 108 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_108 : Rows 51 108 109 := single (bind c_51_108_0.down c_51_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_109 : PLift (many 51 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_109 : Rows 51 109 110 := block c_51_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_110_0 : PLift (cut 51 110 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_110_1 : PLift (rest 51 110 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_110 : Rows 51 110 111 := single (bind c_51_110_0.down c_51_110_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_5 : PLift (many 52 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_5 : Rows 52 5 6 := block c_52_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_49_0 : PLift (cut 52 49 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_49_1 : PLift (rest 52 49 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_49 : Rows 52 49 50 := single (bind c_52_49_0.down c_52_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_56_0 : PLift (cut 52 56 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_56_1 : PLift (rest 52 56 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_56 : Rows 52 56 57 := single (bind c_52_56_0.down c_52_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_80_0 : PLift (cut 52 80 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_80_1 : PLift (rest 52 80 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_80 : Rows 52 80 81 := single (bind c_52_80_0.down c_52_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_90 : PLift (many 52 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_90 : Rows 52 90 91 := block c_52_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_92 : PLift (many 52 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_92 : Rows 52 92 93 := block c_52_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_106_0 : PLift (cut 52 106 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_106_1 : PLift (rest 52 106 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_106 : Rows 52 106 107 := single (bind c_52_106_0.down c_52_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_22_0 : PLift (cut 53 22 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_22_1 : PLift (cut 53 22 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_22_2 : PLift (cut 53 22 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_22_3 : PLift (rest 53 22 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_22 : Rows 53 22 23 := single (bind c_53_22_0.down (bind c_53_22_1.down (bind c_53_22_2.down c_53_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_24_0 : PLift (cut 53 24 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_24_1 : PLift (cut 53 24 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_24_2 : PLift (cut 53 24 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_24_3 : PLift (cut 53 24 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_24_4 : PLift (rest 53 24 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_24 : Rows 53 24 25 := single (bind c_53_24_0.down (bind c_53_24_1.down (bind c_53_24_2.down (bind c_53_24_3.down c_53_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_26_0 : PLift (cut 53 26 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_26_1 : PLift (cut 53 26 11 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_26_2 : PLift (rest 53 26 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_26 : Rows 53 26 27 := single (bind c_53_26_0.down (bind c_53_26_1.down c_53_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_33_0 : PLift (cut 53 33 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_33_1 : PLift (cut 53 33 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_33_2 : PLift (rest 53 33 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_33 : Rows 53 33 34 := single (bind c_53_33_0.down (bind c_53_33_1.down c_53_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_37_0 : PLift (cut 53 37 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_37_1 : PLift (cut 53 37 9 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_37_2 : PLift (rest 53 37 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_37 : Rows 53 37 38 := single (bind c_53_37_0.down (bind c_53_37_1.down c_53_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_51 : PLift (many 53 51 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_51 : Rows 53 51 54 := block c_53_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_59 : PLift (many 53 59 7 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_59 : Rows 53 59 66 := block c_53_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_10_0 : PLift (cut 54 10 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_10_1 : PLift (rest 54 10 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_10 : Rows 54 10 11 := single (bind c_54_10_0.down c_54_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_14 : PLift (many 54 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_14 : Rows 54 14 15 := block c_54_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_39_0 : PLift (cut 54 39 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_39_1 : PLift (cut 54 39 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_39_2 : PLift (rest 54 39 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_39 : Rows 54 39 40 := single (bind c_54_39_0.down (bind c_54_39_1.down c_54_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_53_0 : PLift (cut 54 53 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_53_1 : PLift (cut 54 53 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_53_2 : PLift (cut 54 53 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_53_3 : PLift (cut 54 53 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_53_4 : PLift (cut 54 53 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_53_5 : PLift (rest 54 53 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_53 : Rows 54 53 54 := single (bind c_54_53_0.down (bind c_54_53_1.down (bind c_54_53_2.down (bind c_54_53_3.down (bind c_54_53_4.down c_54_53_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_60_0 : PLift (cut 54 60 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_60_1 : PLift (cut 54 60 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_60_2 : PLift (cut 54 60 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_60_3 : PLift (cut 54 60 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_60_4 : PLift (rest 54 60 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_60 : Rows 54 60 61 := single (bind c_54_60_0.down (bind c_54_60_1.down (bind c_54_60_2.down (bind c_54_60_3.down c_54_60_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_71_0 : PLift (cut 54 71 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_71_1 : PLift (cut 54 71 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_71_2 : PLift (rest 54 71 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_71 : Rows 54 71 72 := single (bind c_54_71_0.down (bind c_54_71_1.down c_54_71_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_73 : PLift (many 54 73 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_73 : Rows 54 73 74 := block c_54_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_84 : PLift (many 54 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_84 : Rows 54 84 85 := block c_54_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_87_0 : PLift (cut 54 87 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_87_1 : PLift (rest 54 87 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_87 : Rows 54 87 88 := single (bind c_54_87_0.down c_54_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_103_0 : PLift (cut 54 103 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_103_1 : PLift (rest 54 103 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_103 : Rows 54 103 104 := single (bind c_54_103_0.down c_54_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_27_0 : PLift (cut 55 27 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_27_1 : PLift (cut 55 27 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_27_2 : PLift (cut 55 27 23 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_27_3 : PLift (cut 55 27 35 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_27_4 : PLift (rest 55 27 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_27 : Rows 55 27 28 := single (bind c_55_27_0.down (bind c_55_27_1.down (bind c_55_27_2.down (bind c_55_27_3.down c_55_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_0 : PLift (cut 55 31 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_1 : PLift (cut 55 31 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_2 : PLift (cut 55 31 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_3 : PLift (cut 55 31 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_4 : PLift (cut 55 31 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_5 : PLift (cut 55 31 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_6 : PLift (cut 55 31 22 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_7 : PLift (cut 55 31 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_8 : PLift (cut 55 31 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_9 : PLift (cut 55 31 40 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_31_10 : PLift (rest 55 31 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_31 : Rows 55 31 32 := single (bind c_55_31_0.down (bind c_55_31_1.down (bind c_55_31_2.down (bind c_55_31_3.down (bind c_55_31_4.down (bind c_55_31_5.down (bind c_55_31_6.down (bind c_55_31_7.down (bind c_55_31_8.down (bind c_55_31_9.down c_55_31_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_0 : PLift (cut 55 33 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_1 : PLift (cut 55 33 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_2 : PLift (cut 55 33 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_3 : PLift (cut 55 33 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_4 : PLift (cut 55 33 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_5 : PLift (cut 55 33 27 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_6 : PLift (cut 55 33 40 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_7 : PLift (cut 55 33 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_33_8 : PLift (rest 55 33 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_33 : Rows 55 33 34 := single (bind c_55_33_0.down (bind c_55_33_1.down (bind c_55_33_2.down (bind c_55_33_3.down (bind c_55_33_4.down (bind c_55_33_5.down (bind c_55_33_6.down (bind c_55_33_7.down c_55_33_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_47_0 : PLift (cut 55 47 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_47_1 : PLift (cut 55 47 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_47_2 : PLift (cut 55 47 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_47_3 : PLift (cut 55 47 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_47_4 : PLift (rest 55 47 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_47 : Rows 55 47 48 := single (bind c_55_47_0.down (bind c_55_47_1.down (bind c_55_47_2.down (bind c_55_47_3.down c_55_47_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_48_0 : PLift (cut 55 48 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_48_1 : PLift (cut 55 48 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_48_2 : PLift (cut 55 48 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_48_3 : PLift (cut 55 48 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_48_4 : PLift (rest 55 48 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_48 : Rows 55 48 49 := single (bind c_55_48_0.down (bind c_55_48_1.down (bind c_55_48_2.down (bind c_55_48_3.down c_55_48_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_54_0 : PLift (cut 55 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_54_1 : PLift (cut 55 54 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_54_2 : PLift (cut 55 54 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_54_3 : PLift (rest 55 54 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_54 : Rows 55 54 55 := single (bind c_55_54_0.down (bind c_55_54_1.down (bind c_55_54_2.down c_55_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_56_0 : PLift (cut 55 56 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_56_1 : PLift (rest 55 56 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_56 : Rows 55 56 57 := single (bind c_55_56_0.down c_55_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_70_0 : PLift (cut 55 70 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_70_1 : PLift (rest 55 70 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_70 : Rows 55 70 71 := single (bind c_55_70_0.down c_55_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_76_0 : PLift (cut 55 76 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_76_1 : PLift (rest 55 76 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_76 : Rows 55 76 77 := single (bind c_55_76_0.down c_55_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_77 : PLift (many 55 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_77 : Rows 55 77 78 := block c_55_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_106_0 : PLift (cut 55 106 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_106_1 : PLift (cut 55 106 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_106_2 : PLift (cut 55 106 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_106_3 : PLift (rest 55 106 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_106 : Rows 55 106 107 := single (bind c_55_106_0.down (bind c_55_106_1.down (bind c_55_106_2.down c_55_106_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_7_0 : PLift (cut 56 7 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_7_1 : PLift (cut 56 7 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_7_2 : PLift (rest 56 7 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_7 : Rows 56 7 8 := single (bind c_56_7_0.down (bind c_56_7_1.down c_56_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_28_0 : PLift (cut 56 28 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_28_1 : PLift (cut 56 28 9 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_28_2 : PLift (cut 56 28 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_28_3 : PLift (cut 56 28 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_28_4 : PLift (cut 56 28 30 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_28_5 : PLift (cut 56 28 38 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_28_6 : PLift (rest 56 28 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_28 : Rows 56 28 29 := single (bind c_56_28_0.down (bind c_56_28_1.down (bind c_56_28_2.down (bind c_56_28_3.down (bind c_56_28_4.down (bind c_56_28_5.down c_56_28_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_0 : PLift (cut 56 37 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_1 : PLift (cut 56 37 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_2 : PLift (cut 56 37 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_3 : PLift (cut 56 37 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_4 : PLift (cut 56 37 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_5 : PLift (cut 56 37 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_6 : PLift (cut 56 37 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_7 : PLift (cut 56 37 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_8 : PLift (cut 56 37 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_9 : PLift (cut 56 37 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_10 : PLift (cut 56 37 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_11 : PLift (cut 56 37 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_12 : PLift (cut 56 37 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_13 : PLift (cut 56 37 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_14 : PLift (cut 56 37 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_15 : PLift (cut 56 37 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_37_16 : PLift (rest 56 37 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_37 : Rows 56 37 38 := single (bind c_56_37_0.down (bind c_56_37_1.down (bind c_56_37_2.down (bind c_56_37_3.down (bind c_56_37_4.down (bind c_56_37_5.down (bind c_56_37_6.down (bind c_56_37_7.down (bind c_56_37_8.down (bind c_56_37_9.down (bind c_56_37_10.down (bind c_56_37_11.down (bind c_56_37_12.down (bind c_56_37_13.down (bind c_56_37_14.down (bind c_56_37_15.down c_56_37_16.down))))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_52_0 : PLift (cut 56 52 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_52_1 : PLift (cut 56 52 4 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_52_2 : PLift (rest 56 52 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_52 : Rows 56 52 53 := single (bind c_56_52_0.down (bind c_56_52_1.down c_56_52_2.down))

end KThree.SupportBatch3
