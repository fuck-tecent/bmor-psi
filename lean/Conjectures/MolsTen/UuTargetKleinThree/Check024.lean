import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_8 : PLift (many 20 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_8 : Rows 20 8 9 := block c_20_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_57_0 : PLift (cut 20 57 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_57_1 : PLift (cut 20 57 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_57_2 : PLift (cut 20 57 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_57_3 : PLift (cut 20 57 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_57_4 : PLift (cut 20 57 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_57_5 : PLift (rest 20 57 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_57 : Rows 20 57 58 := single (bind c_20_57_0.down (bind c_20_57_1.down (bind c_20_57_2.down (bind c_20_57_3.down (bind c_20_57_4.down c_20_57_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_23_0 : PLift (cut 21 23 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_23_1 : PLift (cut 21 23 17 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_23_2 : PLift (rest 21 23 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_23 : Rows 21 23 24 := single (bind c_21_23_0.down (bind c_21_23_1.down c_21_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_29_0 : PLift (cut 21 29 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_29_1 : PLift (rest 21 29 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_29 : Rows 21 29 30 := single (bind c_21_29_0.down c_21_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_33_0 : PLift (cut 21 33 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_33_1 : PLift (cut 21 33 9 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_33_2 : PLift (rest 21 33 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_33 : Rows 21 33 34 := single (bind c_21_33_0.down (bind c_21_33_1.down c_21_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_28_0 : PLift (cut 22 28 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_28_1 : PLift (rest 22 28 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_28 : Rows 22 28 29 := single (bind c_22_28_0.down c_22_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_18_0 : PLift (cut 23 18 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_18_1 : PLift (cut 23 18 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_18_2 : PLift (cut 23 18 15 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_18_3 : PLift (rest 23 18 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_18 : Rows 23 18 19 := single (bind c_23_18_0.down (bind c_23_18_1.down (bind c_23_18_2.down c_23_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_63 : PLift (many 23 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_63 : Rows 23 63 64 := block c_23_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_4 : PLift (many 24 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_4 : Rows 24 4 5 := block c_24_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_6_0 : PLift (cut 24 6 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_6_1 : PLift (cut 24 6 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_6_2 : PLift (cut 24 6 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_6_3 : PLift (cut 24 6 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_6_4 : PLift (cut 24 6 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_6_5 : PLift (rest 24 6 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_6 : Rows 24 6 7 := single (bind c_24_6_0.down (bind c_24_6_1.down (bind c_24_6_2.down (bind c_24_6_3.down (bind c_24_6_4.down c_24_6_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_9_0 : PLift (cut 24 9 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_9_1 : PLift (cut 24 9 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_9_2 : PLift (cut 24 9 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_9_3 : PLift (rest 24 9 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_9 : Rows 24 9 10 := single (bind c_24_9_0.down (bind c_24_9_1.down (bind c_24_9_2.down c_24_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_30_0 : PLift (cut 24 30 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_30_1 : PLift (rest 24 30 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_30 : Rows 24 30 31 := single (bind c_24_30_0.down c_24_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_35 : PLift (many 24 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_35 : Rows 24 35 36 := block c_24_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_46 : PLift (many 24 46 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_46 : Rows 24 46 49 := block c_24_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_75 : PLift (many 24 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_75 : Rows 24 75 76 := block c_24_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_3_0 : PLift (cut 25 3 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_3_1 : PLift (cut 25 3 16 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_3_2 : PLift (rest 25 3 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_3 : Rows 25 3 4 := single (bind c_25_3_0.down (bind c_25_3_1.down c_25_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_12_0 : PLift (cut 25 12 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_12_1 : PLift (cut 25 12 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_12_2 : PLift (cut 25 12 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_12_3 : PLift (cut 25 12 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_12_4 : PLift (rest 25 12 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_12 : Rows 25 12 13 := single (bind c_25_12_0.down (bind c_25_12_1.down (bind c_25_12_2.down (bind c_25_12_3.down c_25_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_46_0 : PLift (cut 25 46 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_46_1 : PLift (rest 25 46 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_46 : Rows 25 46 47 := single (bind c_25_46_0.down c_25_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_48_0 : PLift (cut 25 48 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_48_1 : PLift (cut 25 48 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_48_2 : PLift (cut 25 48 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_48_3 : PLift (cut 25 48 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_48_4 : PLift (cut 25 48 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_48_5 : PLift (rest 25 48 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_48 : Rows 25 48 49 := single (bind c_25_48_0.down (bind c_25_48_1.down (bind c_25_48_2.down (bind c_25_48_3.down (bind c_25_48_4.down c_25_48_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_49_0 : PLift (cut 25 49 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_49_1 : PLift (cut 25 49 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_49_2 : PLift (rest 25 49 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_49 : Rows 25 49 50 := single (bind c_25_49_0.down (bind c_25_49_1.down c_25_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_53_0 : PLift (cut 25 53 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_53_1 : PLift (rest 25 53 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_53 : Rows 25 53 54 := single (bind c_25_53_0.down c_25_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_58_0 : PLift (cut 25 58 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_58_1 : PLift (rest 25 58 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_58 : Rows 25 58 59 := single (bind c_25_58_0.down c_25_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_76 : PLift (many 25 76 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_76 : Rows 25 76 78 := block c_25_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_78 : PLift (many 25 78 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_78 : Rows 25 78 79 := block c_25_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_85 : PLift (many 25 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_85 : Rows 25 85 86 := block c_25_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_97 : PLift (many 25 97 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_97 : Rows 25 97 100 := block c_25_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_106_0 : PLift (cut 25 106 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_106_1 : PLift (rest 25 106 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_106 : Rows 25 106 107 := single (bind c_25_106_0.down c_25_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_3_0 : PLift (cut 26 3 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_3_1 : PLift (rest 26 3 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_3 : Rows 26 3 4 := single (bind c_26_3_0.down c_26_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_13_0 : PLift (cut 26 13 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_13_1 : PLift (rest 26 13 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_13 : Rows 26 13 14 := single (bind c_26_13_0.down c_26_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_27_0 : PLift (cut 26 27 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_27_1 : PLift (cut 26 27 26 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_27_2 : PLift (rest 26 27 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_27 : Rows 26 27 28 := single (bind c_26_27_0.down (bind c_26_27_1.down c_26_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_32_0 : PLift (cut 26 32 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_32_1 : PLift (rest 26 32 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_32 : Rows 26 32 33 := single (bind c_26_32_0.down c_26_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_41 : PLift (many 26 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_41 : Rows 26 41 42 := block c_26_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_52_0 : PLift (cut 26 52 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_52_1 : PLift (rest 26 52 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_52 : Rows 26 52 53 := single (bind c_26_52_0.down c_26_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_59_0 : PLift (cut 26 59 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_59_1 : PLift (cut 26 59 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_59_2 : PLift (rest 26 59 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_59 : Rows 26 59 60 := single (bind c_26_59_0.down (bind c_26_59_1.down c_26_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_64_0 : PLift (cut 26 64 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_64_1 : PLift (cut 26 64 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_64_2 : PLift (cut 26 64 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_64_3 : PLift (cut 26 64 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_64_4 : PLift (cut 26 64 14 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_64_5 : PLift (rest 26 64 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_64 : Rows 26 64 65 := single (bind c_26_64_0.down (bind c_26_64_1.down (bind c_26_64_2.down (bind c_26_64_3.down (bind c_26_64_4.down c_26_64_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_81 : PLift (many 26 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_81 : Rows 26 81 82 := block c_26_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_3_0 : PLift (cut 27 3 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_3_1 : PLift (rest 27 3 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_3 : Rows 27 3 4 := single (bind c_27_3_0.down c_27_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_6_0 : PLift (cut 27 6 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_6_1 : PLift (cut 27 6 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_6_2 : PLift (cut 27 6 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_6_3 : PLift (cut 27 6 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_6_4 : PLift (rest 27 6 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_6 : Rows 27 6 7 := single (bind c_27_6_0.down (bind c_27_6_1.down (bind c_27_6_2.down (bind c_27_6_3.down c_27_6_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_10_0 : PLift (cut 27 10 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_10_1 : PLift (cut 27 10 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_10_2 : PLift (cut 27 10 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_10_3 : PLift (rest 27 10 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_10 : Rows 27 10 11 := single (bind c_27_10_0.down (bind c_27_10_1.down (bind c_27_10_2.down c_27_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_66 : PLift (many 27 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_66 : Rows 27 66 67 := block c_27_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_68_0 : PLift (cut 27 68 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_68_1 : PLift (cut 27 68 14 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_68_2 : PLift (rest 27 68 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_68 : Rows 27 68 69 := single (bind c_27_68_0.down (bind c_27_68_1.down c_27_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_21_0 : PLift (cut 28 21 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_21_1 : PLift (rest 28 21 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_21 : Rows 28 21 22 := single (bind c_28_21_0.down c_28_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_30_0 : PLift (cut 28 30 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_30_1 : PLift (rest 28 30 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_30 : Rows 28 30 31 := single (bind c_28_30_0.down c_28_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_77_0 : PLift (cut 28 77 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_77_1 : PLift (cut 28 77 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_77_2 : PLift (cut 28 77 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_77_3 : PLift (cut 28 77 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_77_4 : PLift (cut 28 77 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_77_5 : PLift (rest 28 77 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_77 : Rows 28 77 78 := single (bind c_28_77_0.down (bind c_28_77_1.down (bind c_28_77_2.down (bind c_28_77_3.down (bind c_28_77_4.down c_28_77_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_112 : PLift (many 28 112 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_112 : Rows 28 112 150 := block c_28_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_13_0 : PLift (cut 29 13 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_13_1 : PLift (rest 29 13 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_13 : Rows 29 13 14 := single (bind c_29_13_0.down c_29_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_15_0 : PLift (cut 29 15 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_15_1 : PLift (cut 29 15 21 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_15_2 : PLift (rest 29 15 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_15 : Rows 29 15 16 := single (bind c_29_15_0.down (bind c_29_15_1.down c_29_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_17_0 : PLift (cut 29 17 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_17_1 : PLift (cut 29 17 33 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_17_2 : PLift (rest 29 17 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_17 : Rows 29 17 18 := single (bind c_29_17_0.down (bind c_29_17_1.down c_29_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_23_0 : PLift (cut 29 23 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_23_1 : PLift (cut 29 23 15 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_23_2 : PLift (rest 29 23 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_23 : Rows 29 23 24 := single (bind c_29_23_0.down (bind c_29_23_1.down c_29_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_29_0 : PLift (cut 29 29 0 42 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_29_1 : PLift (cut 29 29 42 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_29_2 : PLift (rest 29 29 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_29 : Rows 29 29 30 := single (bind c_29_29_0.down (bind c_29_29_1.down c_29_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_42 : PLift (many 29 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_42 : Rows 29 42 43 := block c_29_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_48 : PLift (many 29 48 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_48 : Rows 29 48 50 := block c_29_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_59_0 : PLift (cut 29 59 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_59_1 : PLift (rest 29 59 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_59 : Rows 29 59 60 := single (bind c_29_59_0.down c_29_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_66_0 : PLift (cut 29 66 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_66_1 : PLift (cut 29 66 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_66_2 : PLift (rest 29 66 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_66 : Rows 29 66 67 := single (bind c_29_66_0.down (bind c_29_66_1.down c_29_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_70_0 : PLift (cut 29 70 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_70_1 : PLift (cut 29 70 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_70_2 : PLift (cut 29 70 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_70_3 : PLift (rest 29 70 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_70 : Rows 29 70 71 := single (bind c_29_70_0.down (bind c_29_70_1.down (bind c_29_70_2.down c_29_70_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_101_0 : PLift (cut 29 101 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_101_1 : PLift (rest 29 101 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_101 : Rows 29 101 102 := single (bind c_29_101_0.down c_29_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_20_0 : PLift (cut 30 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_20_1 : PLift (cut 30 20 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_20_2 : PLift (cut 30 20 17 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_20_3 : PLift (rest 30 20 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_20 : Rows 30 20 21 := single (bind c_30_20_0.down (bind c_30_20_1.down (bind c_30_20_2.down c_30_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_21_0 : PLift (cut 30 21 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_21_1 : PLift (cut 30 21 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_21_2 : PLift (cut 30 21 25 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_21_3 : PLift (rest 30 21 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_21 : Rows 30 21 22 := single (bind c_30_21_0.down (bind c_30_21_1.down (bind c_30_21_2.down c_30_21_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_32_0 : PLift (cut 30 32 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_32_1 : PLift (cut 30 32 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_32_2 : PLift (cut 30 32 9 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_32_3 : PLift (rest 30 32 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_32 : Rows 30 32 33 := single (bind c_30_32_0.down (bind c_30_32_1.down (bind c_30_32_2.down c_30_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_44 : PLift (many 30 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_44 : Rows 30 44 45 := block c_30_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_0 : PLift (cut 30 45 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_1 : PLift (cut 30 45 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_2 : PLift (cut 30 45 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_3 : PLift (cut 30 45 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_4 : PLift (cut 30 45 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_5 : PLift (cut 30 45 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_6 : PLift (cut 30 45 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_7 : PLift (cut 30 45 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_45_8 : PLift (rest 30 45 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_45 : Rows 30 45 46 := single (bind c_30_45_0.down (bind c_30_45_1.down (bind c_30_45_2.down (bind c_30_45_3.down (bind c_30_45_4.down (bind c_30_45_5.down (bind c_30_45_6.down (bind c_30_45_7.down c_30_45_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_55_0 : PLift (cut 30 55 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_55_1 : PLift (cut 30 55 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_55_2 : PLift (cut 30 55 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_55_3 : PLift (rest 30 55 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_55 : Rows 30 55 56 := single (bind c_30_55_0.down (bind c_30_55_1.down (bind c_30_55_2.down c_30_55_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_57_0 : PLift (cut 30 57 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_57_1 : PLift (cut 30 57 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_57_2 : PLift (cut 30 57 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_57_3 : PLift (rest 30 57 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_57 : Rows 30 57 58 := single (bind c_30_57_0.down (bind c_30_57_1.down (bind c_30_57_2.down c_30_57_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_0 : PLift (cut 30 62 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_1 : PLift (cut 30 62 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_2 : PLift (cut 30 62 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_3 : PLift (cut 30 62 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_4 : PLift (cut 30 62 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_5 : PLift (cut 30 62 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_6 : PLift (cut 30 62 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_7 : PLift (cut 30 62 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_8 : PLift (cut 30 62 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_9 : PLift (cut 30 62 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_62_10 : PLift (rest 30 62 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_62 : Rows 30 62 63 := single (bind c_30_62_0.down (bind c_30_62_1.down (bind c_30_62_2.down (bind c_30_62_3.down (bind c_30_62_4.down (bind c_30_62_5.down (bind c_30_62_6.down (bind c_30_62_7.down (bind c_30_62_8.down (bind c_30_62_9.down c_30_62_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_65_0 : PLift (cut 30 65 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_65_1 : PLift (cut 30 65 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_65_2 : PLift (cut 30 65 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_65_3 : PLift (cut 30 65 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_65_4 : PLift (cut 30 65 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_65_5 : PLift (cut 30 65 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_65_6 : PLift (rest 30 65 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_65 : Rows 30 65 66 := single (bind c_30_65_0.down (bind c_30_65_1.down (bind c_30_65_2.down (bind c_30_65_3.down (bind c_30_65_4.down (bind c_30_65_5.down c_30_65_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_85 : PLift (many 30 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_85 : Rows 30 85 86 := block c_30_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_96_0 : PLift (cut 30 96 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_96_1 : PLift (rest 30 96 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_96 : Rows 30 96 97 := single (bind c_30_96_0.down c_30_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_105_0 : PLift (cut 30 105 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_105_1 : PLift (cut 30 105 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_105_2 : PLift (rest 30 105 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_105 : Rows 30 105 106 := single (bind c_30_105_0.down (bind c_30_105_1.down c_30_105_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_3_0 : PLift (cut 31 3 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_3_1 : PLift (cut 31 3 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_3_2 : PLift (cut 31 3 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_3_3 : PLift (cut 31 3 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_3_4 : PLift (rest 31 3 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_3 : Rows 31 3 4 := single (bind c_31_3_0.down (bind c_31_3_1.down (bind c_31_3_2.down (bind c_31_3_3.down c_31_3_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_8_0 : PLift (cut 31 8 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_8_1 : PLift (cut 31 8 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_8_2 : PLift (cut 31 8 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_8_3 : PLift (cut 31 8 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_8_4 : PLift (cut 31 8 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_8_5 : PLift (rest 31 8 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_8 : Rows 31 8 9 := single (bind c_31_8_0.down (bind c_31_8_1.down (bind c_31_8_2.down (bind c_31_8_3.down (bind c_31_8_4.down c_31_8_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_12_0 : PLift (cut 31 12 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_12_1 : PLift (cut 31 12 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_12_2 : PLift (cut 31 12 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_12_3 : PLift (cut 31 12 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_12_4 : PLift (cut 31 12 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_12_5 : PLift (cut 31 12 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_12_6 : PLift (rest 31 12 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_12 : Rows 31 12 13 := single (bind c_31_12_0.down (bind c_31_12_1.down (bind c_31_12_2.down (bind c_31_12_3.down (bind c_31_12_4.down (bind c_31_12_5.down c_31_12_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_14_0 : PLift (cut 31 14 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_14_1 : PLift (cut 31 14 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_14_2 : PLift (cut 31 14 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_14_3 : PLift (cut 31 14 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_14_4 : PLift (cut 31 14 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_14_5 : PLift (rest 31 14 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_14 : Rows 31 14 15 := single (bind c_31_14_0.down (bind c_31_14_1.down (bind c_31_14_2.down (bind c_31_14_3.down (bind c_31_14_4.down c_31_14_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_40_0 : PLift (cut 31 40 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_40_1 : PLift (cut 31 40 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_40_2 : PLift (rest 31 40 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_40 : Rows 31 40 41 := single (bind c_31_40_0.down (bind c_31_40_1.down c_31_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_65_0 : PLift (cut 31 65 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_65_1 : PLift (cut 31 65 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_65_2 : PLift (cut 31 65 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_65_3 : PLift (cut 31 65 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_65_4 : PLift (rest 31 65 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_65 : Rows 31 65 66 := single (bind c_31_65_0.down (bind c_31_65_1.down (bind c_31_65_2.down (bind c_31_65_3.down c_31_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_66_0 : PLift (cut 31 66 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_66_1 : PLift (cut 31 66 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_66_2 : PLift (cut 31 66 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_66_3 : PLift (cut 31 66 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_66_4 : PLift (rest 31 66 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_66 : Rows 31 66 67 := single (bind c_31_66_0.down (bind c_31_66_1.down (bind c_31_66_2.down (bind c_31_66_3.down c_31_66_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_95 : PLift (many 31 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_95 : Rows 31 95 96 := block c_31_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_105_0 : PLift (cut 31 105 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_105_1 : PLift (rest 31 105 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_105 : Rows 31 105 106 := single (bind c_31_105_0.down c_31_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_107_0 : PLift (cut 31 107 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_107_1 : PLift (cut 31 107 4 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_107_2 : PLift (rest 31 107 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_107 : Rows 31 107 108 := single (bind c_31_107_0.down (bind c_31_107_1.down c_31_107_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_114 : PLift (many 31 114 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_114 : Rows 31 114 152 := block c_31_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_12_0 : PLift (cut 32 12 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_12_1 : PLift (cut 32 12 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_12_2 : PLift (cut 32 12 15 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_12_3 : PLift (cut 32 12 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_12_4 : PLift (cut 32 12 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_12_5 : PLift (cut 32 12 29 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_12_6 : PLift (rest 32 12 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_12 : Rows 32 12 13 := single (bind c_32_12_0.down (bind c_32_12_1.down (bind c_32_12_2.down (bind c_32_12_3.down (bind c_32_12_4.down (bind c_32_12_5.down c_32_12_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_0 : PLift (cut 32 14 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_1 : PLift (cut 32 14 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_2 : PLift (cut 32 14 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_3 : PLift (cut 32 14 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_4 : PLift (cut 32 14 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_5 : PLift (cut 32 14 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_6 : PLift (cut 32 14 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_7 : PLift (cut 32 14 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_8 : PLift (cut 32 14 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_14_9 : PLift (rest 32 14 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_14 : Rows 32 14 15 := single (bind c_32_14_0.down (bind c_32_14_1.down (bind c_32_14_2.down (bind c_32_14_3.down (bind c_32_14_4.down (bind c_32_14_5.down (bind c_32_14_6.down (bind c_32_14_7.down (bind c_32_14_8.down c_32_14_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_54 : PLift (many 32 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_54 : Rows 32 54 55 := block c_32_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_64_0 : PLift (cut 32 64 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_64_1 : PLift (rest 32 64 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_64 : Rows 32 64 65 := single (bind c_32_64_0.down c_32_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_67_0 : PLift (cut 32 67 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_67_1 : PLift (cut 32 67 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_67_2 : PLift (rest 32 67 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_67 : Rows 32 67 68 := single (bind c_32_67_0.down (bind c_32_67_1.down c_32_67_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_108_0 : PLift (cut 32 108 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_108_1 : PLift (cut 32 108 2 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_108_2 : PLift (rest 32 108 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_108 : Rows 32 108 109 := single (bind c_32_108_0.down (bind c_32_108_1.down c_32_108_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_111_0 : PLift (cut 32 111 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_111_1 : PLift (rest 32 111 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_111 : Rows 32 111 112 := single (bind c_32_111_0.down c_32_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_37_0 : PLift (cut 33 37 0 40 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_37_1 : PLift (rest 33 37 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_37 : Rows 33 37 38 := single (bind c_33_37_0.down c_33_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_67_0 : PLift (cut 33 67 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_67_1 : PLift (rest 33 67 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_67 : Rows 33 67 68 := single (bind c_33_67_0.down c_33_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_77 : PLift (many 33 77 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_77 : Rows 33 77 80 := block c_33_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_98 : PLift (many 33 98 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_98 : Rows 33 98 100 := block c_33_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_103 : PLift (many 33 103 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_103 : Rows 33 103 106 := block c_33_103.down

end KThree.SupportBatch3
