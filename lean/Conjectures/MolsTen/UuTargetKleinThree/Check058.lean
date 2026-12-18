import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_8 : PLift (many 57 8 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_8 : Rows 57 8 10 := block c_57_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_36_0 : PLift (cut 57 36 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_36_1 : PLift (rest 57 36 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_36 : Rows 57 36 37 := single (bind c_57_36_0.down c_57_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_56 : PLift (many 57 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_56 : Rows 57 56 57 := block c_57_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_58_0 : PLift (cut 57 58 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_58_1 : PLift (cut 57 58 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_58_2 : PLift (rest 57 58 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_58 : Rows 57 58 59 := single (bind c_57_58_0.down (bind c_57_58_1.down c_57_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_65_0 : PLift (cut 57 65 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_65_1 : PLift (cut 57 65 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_65_2 : PLift (cut 57 65 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_65_3 : PLift (cut 57 65 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_65_4 : PLift (cut 57 65 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_65_5 : PLift (cut 57 65 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_65_6 : PLift (rest 57 65 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_65 : Rows 57 65 66 := single (bind c_57_65_0.down (bind c_57_65_1.down (bind c_57_65_2.down (bind c_57_65_3.down (bind c_57_65_4.down (bind c_57_65_5.down c_57_65_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_76 : PLift (many 57 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_76 : Rows 57 76 77 := block c_57_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_78 : PLift (many 57 78 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_78 : Rows 57 78 79 := block c_57_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_32_0 : PLift (cut 58 32 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_32_1 : PLift (cut 58 32 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_32_2 : PLift (cut 58 32 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_32_3 : PLift (cut 58 32 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_32_4 : PLift (cut 58 32 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_32_5 : PLift (cut 58 32 40 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_32_6 : PLift (rest 58 32 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_32 : Rows 58 32 33 := single (bind c_58_32_0.down (bind c_58_32_1.down (bind c_58_32_2.down (bind c_58_32_3.down (bind c_58_32_4.down (bind c_58_32_5.down c_58_32_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_35_0 : PLift (cut 58 35 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_35_1 : PLift (cut 58 35 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_35_2 : PLift (cut 58 35 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_35_3 : PLift (rest 58 35 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_35 : Rows 58 35 36 := single (bind c_58_35_0.down (bind c_58_35_1.down (bind c_58_35_2.down c_58_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_38_0 : PLift (cut 58 38 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_38_1 : PLift (rest 58 38 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_38 : Rows 58 38 39 := single (bind c_58_38_0.down c_58_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_41_0 : PLift (cut 58 41 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_41_1 : PLift (cut 58 41 5 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_41_2 : PLift (cut 58 41 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_41_3 : PLift (rest 58 41 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_41 : Rows 58 41 42 := single (bind c_58_41_0.down (bind c_58_41_1.down (bind c_58_41_2.down c_58_41_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_0 : PLift (cut 58 67 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_1 : PLift (cut 58 67 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_2 : PLift (cut 58 67 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_3 : PLift (cut 58 67 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_4 : PLift (cut 58 67 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_5 : PLift (cut 58 67 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_6 : PLift (cut 58 67 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_67_7 : PLift (rest 58 67 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_67 : Rows 58 67 68 := single (bind c_58_67_0.down (bind c_58_67_1.down (bind c_58_67_2.down (bind c_58_67_3.down (bind c_58_67_4.down (bind c_58_67_5.down (bind c_58_67_6.down c_58_67_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_11_0 : PLift (cut 59 11 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_11_1 : PLift (rest 59 11 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_11 : Rows 59 11 12 := single (bind c_59_11_0.down c_59_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_32_0 : PLift (cut 59 32 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_32_1 : PLift (cut 59 32 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_32_2 : PLift (cut 59 32 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_32_3 : PLift (cut 59 32 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_32_4 : PLift (cut 59 32 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_32_5 : PLift (rest 59 32 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_32 : Rows 59 32 33 := single (bind c_59_32_0.down (bind c_59_32_1.down (bind c_59_32_2.down (bind c_59_32_3.down (bind c_59_32_4.down c_59_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_35_0 : PLift (cut 59 35 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_35_1 : PLift (cut 59 35 2 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_35_2 : PLift (cut 59 35 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_35_3 : PLift (cut 59 35 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_35_4 : PLift (rest 59 35 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_35 : Rows 59 35 36 := single (bind c_59_35_0.down (bind c_59_35_1.down (bind c_59_35_2.down (bind c_59_35_3.down c_59_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_53 : PLift (many 59 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_53 : Rows 59 53 54 := block c_59_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_54 : PLift (many 59 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_54 : Rows 59 54 55 := block c_59_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_9 : PLift (many 60 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_9 : Rows 60 9 10 := block c_60_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_30_0 : PLift (cut 60 30 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_30_1 : PLift (rest 60 30 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_30 : Rows 60 30 31 := single (bind c_60_30_0.down c_60_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_43_0 : PLift (cut 60 43 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_43_1 : PLift (rest 60 43 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_43 : Rows 60 43 44 := single (bind c_60_43_0.down c_60_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_61_0 : PLift (cut 60 61 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_61_1 : PLift (rest 60 61 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_61 : Rows 60 61 62 := single (bind c_60_61_0.down c_60_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_95 : PLift (many 60 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_95 : Rows 60 95 96 := block c_60_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_109 : PLift (many 60 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_109 : Rows 60 109 110 := block c_60_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_11_0 : PLift (cut 61 11 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_11_1 : PLift (cut 61 11 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_11_2 : PLift (cut 61 11 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_11_3 : PLift (rest 61 11 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_11 : Rows 61 11 12 := single (bind c_61_11_0.down (bind c_61_11_1.down (bind c_61_11_2.down c_61_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_13_0 : PLift (cut 61 13 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_13_1 : PLift (cut 61 13 7 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_13_2 : PLift (rest 61 13 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_13 : Rows 61 13 14 := single (bind c_61_13_0.down (bind c_61_13_1.down c_61_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_21_0 : PLift (cut 61 21 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_21_1 : PLift (cut 61 21 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_21_2 : PLift (cut 61 21 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_21_3 : PLift (cut 61 21 23 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_21_4 : PLift (cut 61 21 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_21_5 : PLift (rest 61 21 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_21 : Rows 61 21 22 := single (bind c_61_21_0.down (bind c_61_21_1.down (bind c_61_21_2.down (bind c_61_21_3.down (bind c_61_21_4.down c_61_21_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_24_0 : PLift (cut 61 24 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_24_1 : PLift (cut 61 24 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_24_2 : PLift (cut 61 24 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_24_3 : PLift (cut 61 24 32 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_24_4 : PLift (rest 61 24 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_24 : Rows 61 24 25 := single (bind c_61_24_0.down (bind c_61_24_1.down (bind c_61_24_2.down (bind c_61_24_3.down c_61_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_26_0 : PLift (cut 61 26 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_26_1 : PLift (cut 61 26 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_26_2 : PLift (cut 61 26 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_26_3 : PLift (cut 61 26 19 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_26_4 : PLift (rest 61 26 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_26 : Rows 61 26 27 := single (bind c_61_26_0.down (bind c_61_26_1.down (bind c_61_26_2.down (bind c_61_26_3.down c_61_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_0 : PLift (cut 61 33 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_1 : PLift (cut 61 33 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_2 : PLift (cut 61 33 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_3 : PLift (cut 61 33 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_4 : PLift (cut 61 33 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_5 : PLift (cut 61 33 32 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_6 : PLift (cut 61 33 42 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_33_7 : PLift (rest 61 33 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_33 : Rows 61 33 34 := single (bind c_61_33_0.down (bind c_61_33_1.down (bind c_61_33_2.down (bind c_61_33_3.down (bind c_61_33_4.down (bind c_61_33_5.down (bind c_61_33_6.down c_61_33_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_49_0 : PLift (cut 61 49 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_49_1 : PLift (cut 61 49 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_49_2 : PLift (cut 61 49 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_49_3 : PLift (rest 61 49 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_49 : Rows 61 49 50 := single (bind c_61_49_0.down (bind c_61_49_1.down (bind c_61_49_2.down c_61_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_62_0 : PLift (cut 61 62 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_62_1 : PLift (cut 61 62 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_62_2 : PLift (cut 61 62 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_62_3 : PLift (rest 61 62 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_62 : Rows 61 62 63 := single (bind c_61_62_0.down (bind c_61_62_1.down (bind c_61_62_2.down c_61_62_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_77 : PLift (many 61 77 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_77 : Rows 61 77 82 := block c_61_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_104_0 : PLift (cut 61 104 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_104_1 : PLift (rest 61 104 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_104 : Rows 61 104 105 := single (bind c_61_104_0.down c_61_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_114 : PLift (many 61 114 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_114 : Rows 61 114 115 := block c_61_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_3_0 : PLift (cut 62 3 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_3_1 : PLift (cut 62 3 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_3_2 : PLift (rest 62 3 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_3 : Rows 62 3 4 := single (bind c_62_3_0.down (bind c_62_3_1.down c_62_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_4_0 : PLift (cut 62 4 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_4_1 : PLift (rest 62 4 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_4 : Rows 62 4 5 := single (bind c_62_4_0.down c_62_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_11_0 : PLift (cut 62 11 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_11_1 : PLift (cut 62 11 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_11_2 : PLift (rest 62 11 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_11 : Rows 62 11 12 := single (bind c_62_11_0.down (bind c_62_11_1.down c_62_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_13_0 : PLift (cut 62 13 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_13_1 : PLift (cut 62 13 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_13_2 : PLift (rest 62 13 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_13 : Rows 62 13 14 := single (bind c_62_13_0.down (bind c_62_13_1.down c_62_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_23_0 : PLift (cut 62 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_23_1 : PLift (cut 62 23 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_23_2 : PLift (cut 62 23 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_23_3 : PLift (cut 62 23 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_23_4 : PLift (cut 62 23 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_23_5 : PLift (rest 62 23 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_23 : Rows 62 23 24 := single (bind c_62_23_0.down (bind c_62_23_1.down (bind c_62_23_2.down (bind c_62_23_3.down (bind c_62_23_4.down c_62_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_30_0 : PLift (cut 62 30 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_30_1 : PLift (cut 62 30 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_30_2 : PLift (rest 62 30 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_30 : Rows 62 30 31 := single (bind c_62_30_0.down (bind c_62_30_1.down c_62_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_43_0 : PLift (cut 62 43 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_43_1 : PLift (cut 62 43 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_43_2 : PLift (rest 62 43 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_43 : Rows 62 43 44 := single (bind c_62_43_0.down (bind c_62_43_1.down c_62_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_50 : PLift (many 62 50 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_50 : Rows 62 50 54 := block c_62_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_56 : PLift (many 62 56 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_56 : Rows 62 56 60 := block c_62_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_64_0 : PLift (cut 62 64 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_64_1 : PLift (cut 62 64 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_64_2 : PLift (rest 62 64 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_64 : Rows 62 64 65 := single (bind c_62_64_0.down (bind c_62_64_1.down c_62_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_23_0 : PLift (cut 63 23 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_23_1 : PLift (cut 63 23 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_23_2 : PLift (cut 63 23 27 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_23_3 : PLift (cut 63 23 40 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_23_4 : PLift (rest 63 23 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_23 : Rows 63 23 24 := single (bind c_63_23_0.down (bind c_63_23_1.down (bind c_63_23_2.down (bind c_63_23_3.down c_63_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_32_0 : PLift (cut 63 32 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_32_1 : PLift (rest 63 32 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_32 : Rows 63 32 33 := single (bind c_63_32_0.down c_63_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_63 : PLift (many 63 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_63 : Rows 63 63 64 := block c_63_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_71_0 : PLift (cut 63 71 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_71_1 : PLift (cut 63 71 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_71_2 : PLift (cut 63 71 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_71_3 : PLift (cut 63 71 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_71_4 : PLift (cut 63 71 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_71_5 : PLift (rest 63 71 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_71 : Rows 63 71 72 := single (bind c_63_71_0.down (bind c_63_71_1.down (bind c_63_71_2.down (bind c_63_71_3.down (bind c_63_71_4.down c_63_71_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_104 : PLift (many 63 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_104 : Rows 63 104 105 := block c_63_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_13_0 : PLift (cut 64 13 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_13_1 : PLift (cut 64 13 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_13_2 : PLift (cut 64 13 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_13_3 : PLift (cut 64 13 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_13_4 : PLift (rest 64 13 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_13 : Rows 64 13 14 := single (bind c_64_13_0.down (bind c_64_13_1.down (bind c_64_13_2.down (bind c_64_13_3.down c_64_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_28_0 : PLift (cut 64 28 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_28_1 : PLift (cut 64 28 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_28_2 : PLift (cut 64 28 16 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_28_3 : PLift (cut 64 28 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_28_4 : PLift (rest 64 28 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_28 : Rows 64 28 29 := single (bind c_64_28_0.down (bind c_64_28_1.down (bind c_64_28_2.down (bind c_64_28_3.down c_64_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_37_0 : PLift (cut 64 37 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_37_1 : PLift (cut 64 37 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_37_2 : PLift (cut 64 37 27 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_37_3 : PLift (rest 64 37 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_37 : Rows 64 37 38 := single (bind c_64_37_0.down (bind c_64_37_1.down (bind c_64_37_2.down c_64_37_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_62_0 : PLift (cut 64 62 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_62_1 : PLift (rest 64 62 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_62 : Rows 64 62 63 := single (bind c_64_62_0.down c_64_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_65_0 : PLift (cut 64 65 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_65_1 : PLift (rest 64 65 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_65 : Rows 64 65 66 := single (bind c_64_65_0.down c_64_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_66 : PLift (many 64 66 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_66 : Rows 64 66 68 := block c_64_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_94_0 : PLift (cut 64 94 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_94_1 : PLift (rest 64 94 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_94 : Rows 64 94 95 := single (bind c_64_94_0.down c_64_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_12_0 : PLift (cut 65 12 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_12_1 : PLift (rest 65 12 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_12 : Rows 65 12 13 := single (bind c_65_12_0.down c_65_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_20_0 : PLift (cut 65 20 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_20_1 : PLift (cut 65 20 25 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_20_2 : PLift (rest 65 20 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_20 : Rows 65 20 21 := single (bind c_65_20_0.down (bind c_65_20_1.down c_65_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_34_0 : PLift (cut 65 34 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_34_1 : PLift (cut 65 34 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_34_2 : PLift (rest 65 34 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_34 : Rows 65 34 35 := single (bind c_65_34_0.down (bind c_65_34_1.down c_65_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_40_0 : PLift (cut 65 40 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_40_1 : PLift (cut 65 40 9 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_40_2 : PLift (rest 65 40 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_40 : Rows 65 40 41 := single (bind c_65_40_0.down (bind c_65_40_1.down c_65_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_59_0 : PLift (cut 65 59 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_59_1 : PLift (rest 65 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_59 : Rows 65 59 60 := single (bind c_65_59_0.down c_65_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_85_0 : PLift (cut 65 85 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_85_1 : PLift (cut 65 85 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_85_2 : PLift (rest 65 85 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_85 : Rows 65 85 86 := single (bind c_65_85_0.down (bind c_65_85_1.down c_65_85_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_94_0 : PLift (cut 65 94 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_94_1 : PLift (rest 65 94 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_94 : Rows 65 94 95 := single (bind c_65_94_0.down c_65_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_95 : PLift (many 65 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_95 : Rows 65 95 96 := block c_65_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_97 : PLift (many 65 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_97 : Rows 65 97 98 := block c_65_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_106_0 : PLift (cut 65 106 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_106_1 : PLift (rest 65 106 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_106 : Rows 65 106 107 := single (bind c_65_106_0.down c_65_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_0_0 : PLift (cut 66 0 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_0_1 : PLift (rest 66 0 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_0 : Rows 66 0 1 := single (bind c_66_0_0.down c_66_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_8_0 : PLift (cut 66 8 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_8_1 : PLift (rest 66 8 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_8 : Rows 66 8 9 := single (bind c_66_8_0.down c_66_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_25_0 : PLift (cut 66 25 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_25_1 : PLift (rest 66 25 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_25 : Rows 66 25 26 := single (bind c_66_25_0.down c_66_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_50_0 : PLift (cut 66 50 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_50_1 : PLift (cut 66 50 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_50_2 : PLift (rest 66 50 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_50 : Rows 66 50 51 := single (bind c_66_50_0.down (bind c_66_50_1.down c_66_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_54_0 : PLift (cut 66 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_54_1 : PLift (rest 66 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_54 : Rows 66 54 55 := single (bind c_66_54_0.down c_66_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_100_0 : PLift (cut 66 100 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_100_1 : PLift (rest 66 100 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_100 : Rows 66 100 101 := single (bind c_66_100_0.down c_66_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_5 : PLift (many 67 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_5 : Rows 67 5 6 := block c_67_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_10_0 : PLift (cut 67 10 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_10_1 : PLift (rest 67 10 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_10 : Rows 67 10 11 := single (bind c_67_10_0.down c_67_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_15_0 : PLift (cut 67 15 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_15_1 : PLift (cut 67 15 19 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_15_2 : PLift (rest 67 15 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_15 : Rows 67 15 16 := single (bind c_67_15_0.down (bind c_67_15_1.down c_67_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_16_0 : PLift (cut 67 16 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_16_1 : PLift (cut 67 16 15 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_16_2 : PLift (cut 67 16 37 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_16_3 : PLift (rest 67 16 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_16 : Rows 67 16 17 := single (bind c_67_16_0.down (bind c_67_16_1.down (bind c_67_16_2.down c_67_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_26 : PLift (many 67 26 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_26 : Rows 67 26 27 := block c_67_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_47_0 : PLift (cut 67 47 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_47_1 : PLift (cut 67 47 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_47_2 : PLift (rest 67 47 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_47 : Rows 67 47 48 := single (bind c_67_47_0.down (bind c_67_47_1.down c_67_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_104_0 : PLift (cut 67 104 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_104_1 : PLift (rest 67 104 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_104 : Rows 67 104 105 := single (bind c_67_104_0.down c_67_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_7_0 : PLift (cut 68 7 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_7_1 : PLift (cut 68 7 22 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_7_2 : PLift (rest 68 7 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_7 : Rows 68 7 8 := single (bind c_68_7_0.down (bind c_68_7_1.down c_68_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_20_0 : PLift (cut 68 20 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_20_1 : PLift (cut 68 20 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_20_2 : PLift (rest 68 20 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_20 : Rows 68 20 21 := single (bind c_68_20_0.down (bind c_68_20_1.down c_68_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_29_0 : PLift (cut 68 29 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_29_1 : PLift (cut 68 29 14 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_29_2 : PLift (rest 68 29 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_29 : Rows 68 29 30 := single (bind c_68_29_0.down (bind c_68_29_1.down c_68_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_48_0 : PLift (cut 68 48 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_48_1 : PLift (rest 68 48 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_48 : Rows 68 48 49 := single (bind c_68_48_0.down c_68_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_64_0 : PLift (cut 68 64 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_64_1 : PLift (rest 68 64 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_64 : Rows 68 64 65 := single (bind c_68_64_0.down c_68_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_70_0 : PLift (cut 68 70 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_70_1 : PLift (cut 68 70 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_70_2 : PLift (cut 68 70 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_70_3 : PLift (rest 68 70 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_70 : Rows 68 70 71 := single (bind c_68_70_0.down (bind c_68_70_1.down (bind c_68_70_2.down c_68_70_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_86 : PLift (many 68 86 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_86 : Rows 68 86 87 := block c_68_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_91_0 : PLift (cut 68 91 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_91_1 : PLift (rest 68 91 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_91 : Rows 68 91 92 := single (bind c_68_91_0.down c_68_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_99 : PLift (many 68 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_99 : Rows 68 99 100 := block c_68_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_102 : PLift (many 68 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_102 : Rows 68 102 103 := block c_68_102.down

end KThree.SupportBatch3
