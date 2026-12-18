import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_9 : PLift (many 20 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_9 : Rows 20 9 10 := block c_20_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_36_0 : PLift (cut 20 36 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_36_1 : PLift (cut 20 36 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_36_2 : PLift (cut 20 36 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_36_3 : PLift (rest 20 36 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_36 : Rows 20 36 37 := single (bind c_20_36_0.down (bind c_20_36_1.down (bind c_20_36_2.down c_20_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_56 : PLift (many 20 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_56 : Rows 20 56 57 := block c_20_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_66_0 : PLift (cut 20 66 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_66_1 : PLift (cut 20 66 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_66_2 : PLift (rest 20 66 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_66 : Rows 20 66 67 := single (bind c_20_66_0.down (bind c_20_66_1.down c_20_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_0 : PLift (cut 21 9 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_1 : PLift (cut 21 9 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_2 : PLift (cut 21 9 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_3 : PLift (cut 21 9 18 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_4 : PLift (cut 21 9 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_5 : PLift (cut 21 9 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_6 : PLift (cut 21 9 34 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_9_7 : PLift (rest 21 9 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_9 : Rows 21 9 10 := single (bind c_21_9_0.down (bind c_21_9_1.down (bind c_21_9_2.down (bind c_21_9_3.down (bind c_21_9_4.down (bind c_21_9_5.down (bind c_21_9_6.down c_21_9_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_62_0 : PLift (cut 21 62 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_62_1 : PLift (rest 21 62 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_62 : Rows 21 62 63 := single (bind c_21_62_0.down c_21_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_63_0 : PLift (cut 21 63 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_63_1 : PLift (rest 21 63 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_63 : Rows 21 63 64 := single (bind c_21_63_0.down c_21_63_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_5_0 : PLift (cut 22 5 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_5_1 : PLift (cut 22 5 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_5_2 : PLift (cut 22 5 31 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_5_3 : PLift (rest 22 5 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_5 : Rows 22 5 6 := single (bind c_22_5_0.down (bind c_22_5_1.down (bind c_22_5_2.down c_22_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_15_0 : PLift (cut 22 15 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_15_1 : PLift (rest 22 15 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_15 : Rows 22 15 16 := single (bind c_22_15_0.down c_22_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_17_0 : PLift (cut 22 17 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_17_1 : PLift (rest 22 17 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_17 : Rows 22 17 18 := single (bind c_22_17_0.down c_22_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_32_0 : PLift (cut 22 32 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_32_1 : PLift (rest 22 32 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_32 : Rows 22 32 33 := single (bind c_22_32_0.down c_22_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_40 : PLift (many 22 40 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_40 : Rows 22 40 46 := block c_22_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_9_0 : PLift (cut 23 9 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_9_1 : PLift (rest 23 9 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_9 : Rows 23 9 10 := single (bind c_23_9_0.down c_23_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_11_0 : PLift (cut 23 11 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_11_1 : PLift (cut 23 11 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_11_2 : PLift (cut 23 11 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_11_3 : PLift (cut 23 11 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_11_4 : PLift (cut 23 11 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_11_5 : PLift (rest 23 11 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_11 : Rows 23 11 12 := single (bind c_23_11_0.down (bind c_23_11_1.down (bind c_23_11_2.down (bind c_23_11_3.down (bind c_23_11_4.down c_23_11_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_14_0 : PLift (cut 23 14 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_14_1 : PLift (cut 23 14 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_14_2 : PLift (cut 23 14 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_14_3 : PLift (cut 23 14 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_14_4 : PLift (rest 23 14 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_14 : Rows 23 14 15 := single (bind c_23_14_0.down (bind c_23_14_1.down (bind c_23_14_2.down (bind c_23_14_3.down c_23_14_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_25_0 : PLift (cut 23 25 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_25_1 : PLift (cut 23 25 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_25_2 : PLift (rest 23 25 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_25 : Rows 23 25 26 := single (bind c_23_25_0.down (bind c_23_25_1.down c_23_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_60_0 : PLift (cut 23 60 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_60_1 : PLift (cut 23 60 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_60_2 : PLift (rest 23 60 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_60 : Rows 23 60 61 := single (bind c_23_60_0.down (bind c_23_60_1.down c_23_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_64_0 : PLift (cut 23 64 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_64_1 : PLift (cut 23 64 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_64_2 : PLift (rest 23 64 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_64 : Rows 23 64 65 := single (bind c_23_64_0.down (bind c_23_64_1.down c_23_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_8_0 : PLift (cut 24 8 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_8_1 : PLift (rest 24 8 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_8 : Rows 24 8 9 := single (bind c_24_8_0.down c_24_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_23_0 : PLift (cut 24 23 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_23_1 : PLift (cut 24 23 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_23_2 : PLift (rest 24 23 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_23 : Rows 24 23 24 := single (bind c_24_23_0.down (bind c_24_23_1.down c_24_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_39_0 : PLift (cut 24 39 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_39_1 : PLift (cut 24 39 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_39_2 : PLift (cut 24 39 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_39_3 : PLift (cut 24 39 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_39_4 : PLift (cut 24 39 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_39_5 : PLift (rest 24 39 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_39 : Rows 24 39 40 := single (bind c_24_39_0.down (bind c_24_39_1.down (bind c_24_39_2.down (bind c_24_39_3.down (bind c_24_39_4.down c_24_39_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_58 : PLift (many 24 58 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_58 : Rows 24 58 60 := block c_24_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_15_0 : PLift (cut 25 15 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_15_1 : PLift (cut 25 15 16 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_15_2 : PLift (cut 25 15 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_15_3 : PLift (rest 25 15 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_15 : Rows 25 15 16 := single (bind c_25_15_0.down (bind c_25_15_1.down (bind c_25_15_2.down c_25_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_19_0 : PLift (cut 25 19 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_19_1 : PLift (cut 25 19 19 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_19_2 : PLift (rest 25 19 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_19 : Rows 25 19 20 := single (bind c_25_19_0.down (bind c_25_19_1.down c_25_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_21_0 : PLift (cut 25 21 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_21_1 : PLift (cut 25 21 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_21_2 : PLift (cut 25 21 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_21_3 : PLift (cut 25 21 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_21_4 : PLift (cut 25 21 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_21_5 : PLift (cut 25 21 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_21_6 : PLift (rest 25 21 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_21 : Rows 25 21 22 := single (bind c_25_21_0.down (bind c_25_21_1.down (bind c_25_21_2.down (bind c_25_21_3.down (bind c_25_21_4.down (bind c_25_21_5.down c_25_21_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_29_0 : PLift (cut 25 29 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_29_1 : PLift (cut 25 29 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_29_2 : PLift (rest 25 29 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_29 : Rows 25 29 30 := single (bind c_25_29_0.down (bind c_25_29_1.down c_25_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_33_0 : PLift (cut 25 33 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_33_1 : PLift (cut 25 33 16 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_33_2 : PLift (rest 25 33 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_33 : Rows 25 33 34 := single (bind c_25_33_0.down (bind c_25_33_1.down c_25_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_79_0 : PLift (cut 25 79 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_79_1 : PLift (rest 25 79 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_79 : Rows 25 79 80 := single (bind c_25_79_0.down c_25_79_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_107 : PLift (many 25 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_107 : Rows 25 107 108 := block c_25_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_6_0 : PLift (cut 26 6 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_6_1 : PLift (cut 26 6 16 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_6_2 : PLift (cut 26 6 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_6_3 : PLift (rest 26 6 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_6 : Rows 26 6 7 := single (bind c_26_6_0.down (bind c_26_6_1.down (bind c_26_6_2.down c_26_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_9_0 : PLift (cut 26 9 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_9_1 : PLift (cut 26 9 12 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_9_2 : PLift (rest 26 9 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_9 : Rows 26 9 10 := single (bind c_26_9_0.down (bind c_26_9_1.down c_26_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_31_0 : PLift (cut 26 31 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_31_1 : PLift (cut 26 31 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_31_2 : PLift (cut 26 31 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_31_3 : PLift (cut 26 31 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_31_4 : PLift (cut 26 31 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_31_5 : PLift (rest 26 31 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_31 : Rows 26 31 32 := single (bind c_26_31_0.down (bind c_26_31_1.down (bind c_26_31_2.down (bind c_26_31_3.down (bind c_26_31_4.down c_26_31_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_40 : PLift (many 26 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_40 : Rows 26 40 41 := block c_26_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_42_0 : PLift (cut 26 42 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_42_1 : PLift (rest 26 42 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_42 : Rows 26 42 43 := single (bind c_26_42_0.down c_26_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_56_0 : PLift (cut 26 56 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_56_1 : PLift (cut 26 56 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_56_2 : PLift (cut 26 56 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_56_3 : PLift (rest 26 56 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_56 : Rows 26 56 57 := single (bind c_26_56_0.down (bind c_26_56_1.down (bind c_26_56_2.down c_26_56_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_78 : PLift (many 26 78 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_78 : Rows 26 78 81 := block c_26_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_85_0 : PLift (cut 26 85 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_85_1 : PLift (rest 26 85 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_85 : Rows 26 85 86 := single (bind c_26_85_0.down c_26_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_87 : PLift (many 26 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_87 : Rows 26 87 89 := block c_26_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_92 : PLift (many 26 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_92 : Rows 26 92 93 := block c_26_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_98 : PLift (many 26 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_98 : Rows 26 98 99 := block c_26_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_11_0 : PLift (cut 27 11 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_11_1 : PLift (cut 27 11 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_11_2 : PLift (rest 27 11 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_11 : Rows 27 11 12 := single (bind c_27_11_0.down (bind c_27_11_1.down c_27_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_15 : PLift (many 27 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_15 : Rows 27 15 16 := block c_27_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_18_0 : PLift (cut 27 18 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_18_1 : PLift (cut 27 18 20 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_18_2 : PLift (rest 27 18 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_18 : Rows 27 18 19 := single (bind c_27_18_0.down (bind c_27_18_1.down c_27_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_31_0 : PLift (cut 27 31 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_31_1 : PLift (cut 27 31 19 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_31_2 : PLift (rest 27 31 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_31 : Rows 27 31 32 := single (bind c_27_31_0.down (bind c_27_31_1.down c_27_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_47 : PLift (many 27 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_47 : Rows 27 47 48 := block c_27_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_59_0 : PLift (cut 27 59 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_59_1 : PLift (cut 27 59 7 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_59_2 : PLift (cut 27 59 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_59_3 : PLift (rest 27 59 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_59 : Rows 27 59 60 := single (bind c_27_59_0.down (bind c_27_59_1.down (bind c_27_59_2.down c_27_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_65_0 : PLift (cut 27 65 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_65_1 : PLift (cut 27 65 16 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_65_2 : PLift (rest 27 65 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_65 : Rows 27 65 66 := single (bind c_27_65_0.down (bind c_27_65_1.down c_27_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_110 : PLift (many 27 110 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_110 : Rows 27 110 146 := block c_27_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_8 : PLift (many 28 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_8 : Rows 28 8 9 := block c_28_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_28 : PLift (many 28 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_28 : Rows 28 28 29 := block c_28_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_31_0 : PLift (cut 28 31 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_31_1 : PLift (cut 28 31 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_31_2 : PLift (cut 28 31 15 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_31_3 : PLift (rest 28 31 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_31 : Rows 28 31 32 := single (bind c_28_31_0.down (bind c_28_31_1.down (bind c_28_31_2.down c_28_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_74_0 : PLift (cut 28 74 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_74_1 : PLift (cut 28 74 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_74_2 : PLift (cut 28 74 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_74_3 : PLift (cut 28 74 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_74_4 : PLift (cut 28 74 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_74_5 : PLift (rest 28 74 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_74 : Rows 28 74 75 := single (bind c_28_74_0.down (bind c_28_74_1.down (bind c_28_74_2.down (bind c_28_74_3.down (bind c_28_74_4.down c_28_74_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_25_0 : PLift (cut 29 25 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_25_1 : PLift (cut 29 25 15 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_25_2 : PLift (rest 29 25 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_25 : Rows 29 25 26 := single (bind c_29_25_0.down (bind c_29_25_1.down c_29_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_36_0 : PLift (cut 29 36 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_36_1 : PLift (cut 29 36 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_36_2 : PLift (cut 29 36 26 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_36_3 : PLift (cut 29 36 36 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_36_4 : PLift (rest 29 36 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_36 : Rows 29 36 37 := single (bind c_29_36_0.down (bind c_29_36_1.down (bind c_29_36_2.down (bind c_29_36_3.down c_29_36_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_37_0 : PLift (cut 29 37 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_37_1 : PLift (cut 29 37 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_37_2 : PLift (cut 29 37 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_37_3 : PLift (rest 29 37 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_37 : Rows 29 37 38 := single (bind c_29_37_0.down (bind c_29_37_1.down (bind c_29_37_2.down c_29_37_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_57 : PLift (many 29 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_57 : Rows 29 57 58 := block c_29_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_89 : PLift (many 29 89 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_89 : Rows 29 89 92 := block c_29_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_2_0 : PLift (cut 30 2 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_2_1 : PLift (cut 30 2 12 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_2_2 : PLift (cut 30 2 28 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_2_3 : PLift (rest 30 2 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_2 : Rows 30 2 3 := single (bind c_30_2_0.down (bind c_30_2_1.down (bind c_30_2_2.down c_30_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_12_0 : PLift (cut 30 12 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_12_1 : PLift (cut 30 12 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_12_2 : PLift (cut 30 12 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_12_3 : PLift (cut 30 12 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_12_4 : PLift (cut 30 12 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_12_5 : PLift (cut 30 12 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_12_6 : PLift (rest 30 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_12 : Rows 30 12 13 := single (bind c_30_12_0.down (bind c_30_12_1.down (bind c_30_12_2.down (bind c_30_12_3.down (bind c_30_12_4.down (bind c_30_12_5.down c_30_12_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_27_0 : PLift (cut 30 27 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_27_1 : PLift (cut 30 27 13 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_27_2 : PLift (cut 30 27 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_27_3 : PLift (cut 30 27 40 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_27_4 : PLift (cut 30 27 42 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_27_5 : PLift (rest 30 27 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_27 : Rows 30 27 28 := single (bind c_30_27_0.down (bind c_30_27_1.down (bind c_30_27_2.down (bind c_30_27_3.down (bind c_30_27_4.down c_30_27_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_36_0 : PLift (cut 30 36 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_36_1 : PLift (cut 30 36 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_36_2 : PLift (cut 30 36 33 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_36_3 : PLift (cut 30 36 42 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_36_4 : PLift (rest 30 36 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_36 : Rows 30 36 37 := single (bind c_30_36_0.down (bind c_30_36_1.down (bind c_30_36_2.down (bind c_30_36_3.down c_30_36_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_0 : PLift (cut 30 54 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_1 : PLift (cut 30 54 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_2 : PLift (cut 30 54 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_3 : PLift (cut 30 54 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_4 : PLift (cut 30 54 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_5 : PLift (cut 30 54 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_6 : PLift (cut 30 54 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_7 : PLift (cut 30 54 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_8 : PLift (cut 30 54 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_54_9 : PLift (rest 30 54 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_54 : Rows 30 54 55 := single (bind c_30_54_0.down (bind c_30_54_1.down (bind c_30_54_2.down (bind c_30_54_3.down (bind c_30_54_4.down (bind c_30_54_5.down (bind c_30_54_6.down (bind c_30_54_7.down (bind c_30_54_8.down c_30_54_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_58_0 : PLift (cut 30 58 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_58_1 : PLift (cut 30 58 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_58_2 : PLift (cut 30 58 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_58_3 : PLift (cut 30 58 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_58_4 : PLift (cut 30 58 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_58_5 : PLift (rest 30 58 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_58 : Rows 30 58 59 := single (bind c_30_58_0.down (bind c_30_58_1.down (bind c_30_58_2.down (bind c_30_58_3.down (bind c_30_58_4.down c_30_58_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_70_0 : PLift (cut 30 70 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_70_1 : PLift (rest 30 70 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_70 : Rows 30 70 71 := single (bind c_30_70_0.down c_30_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_81_0 : PLift (cut 30 81 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_81_1 : PLift (rest 30 81 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_81 : Rows 30 81 82 := single (bind c_30_81_0.down c_30_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_82 : PLift (many 30 82 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_82 : Rows 30 82 83 := block c_30_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_97 : PLift (many 30 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_97 : Rows 30 97 98 := block c_30_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_110_0 : PLift (cut 30 110 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_110_1 : PLift (cut 30 110 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_110_2 : PLift (rest 30 110 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_110 : Rows 30 110 111 := single (bind c_30_110_0.down (bind c_30_110_1.down c_30_110_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_0 : PLift (cut 31 16 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_1 : PLift (cut 31 16 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_2 : PLift (cut 31 16 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_3 : PLift (cut 31 16 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_4 : PLift (cut 31 16 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_5 : PLift (cut 31 16 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_6 : PLift (cut 31 16 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_7 : PLift (cut 31 16 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_8 : PLift (cut 31 16 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_9 : PLift (cut 31 16 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_10 : PLift (cut 31 16 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_11 : PLift (cut 31 16 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_16_12 : PLift (rest 31 16 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_16 : Rows 31 16 17 := single (bind c_31_16_0.down (bind c_31_16_1.down (bind c_31_16_2.down (bind c_31_16_3.down (bind c_31_16_4.down (bind c_31_16_5.down (bind c_31_16_6.down (bind c_31_16_7.down (bind c_31_16_8.down (bind c_31_16_9.down (bind c_31_16_10.down (bind c_31_16_11.down c_31_16_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_22_0 : PLift (cut 31 22 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_22_1 : PLift (cut 31 22 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_22_2 : PLift (cut 31 22 5 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_22_3 : PLift (cut 31 22 27 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_22_4 : PLift (rest 31 22 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_22 : Rows 31 22 23 := single (bind c_31_22_0.down (bind c_31_22_1.down (bind c_31_22_2.down (bind c_31_22_3.down c_31_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_23_0 : PLift (cut 31 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_23_1 : PLift (cut 31 23 8 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_23_2 : PLift (rest 31 23 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_23 : Rows 31 23 24 := single (bind c_31_23_0.down (bind c_31_23_1.down c_31_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_70_0 : PLift (cut 31 70 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_70_1 : PLift (rest 31 70 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_70 : Rows 31 70 71 := single (bind c_31_70_0.down c_31_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_72_0 : PLift (cut 31 72 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_72_1 : PLift (cut 31 72 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_72_2 : PLift (cut 31 72 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_72_3 : PLift (cut 31 72 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_72_4 : PLift (cut 31 72 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_72_5 : PLift (rest 31 72 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_72 : Rows 31 72 73 := single (bind c_31_72_0.down (bind c_31_72_1.down (bind c_31_72_2.down (bind c_31_72_3.down (bind c_31_72_4.down c_31_72_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_86 : PLift (many 31 86 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_86 : Rows 31 86 89 := block c_31_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_94_0 : PLift (cut 31 94 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_94_1 : PLift (rest 31 94 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_94 : Rows 31 94 95 := single (bind c_31_94_0.down c_31_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_108_0 : PLift (cut 31 108 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_108_1 : PLift (rest 31 108 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_108 : Rows 31 108 109 := single (bind c_31_108_0.down c_31_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_17_0 : PLift (cut 32 17 0 46 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_17_1 : PLift (rest 32 17 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_17 : Rows 32 17 18 := single (bind c_32_17_0.down c_32_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_26_0 : PLift (cut 32 26 0 40 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_26_1 : PLift (rest 32 26 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_26 : Rows 32 26 27 := single (bind c_32_26_0.down c_32_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_31_0 : PLift (cut 32 31 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_31_1 : PLift (cut 32 31 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_31_2 : PLift (cut 32 31 25 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_31_3 : PLift (rest 32 31 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_31 : Rows 32 31 32 := single (bind c_32_31_0.down (bind c_32_31_1.down (bind c_32_31_2.down c_32_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_35_0 : PLift (cut 32 35 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_35_1 : PLift (cut 32 35 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_35_2 : PLift (cut 32 35 27 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_35_3 : PLift (cut 32 35 38 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_35_4 : PLift (rest 32 35 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_35 : Rows 32 35 36 := single (bind c_32_35_0.down (bind c_32_35_1.down (bind c_32_35_2.down (bind c_32_35_3.down c_32_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_44 : PLift (many 32 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_44 : Rows 32 44 45 := block c_32_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_65_0 : PLift (cut 32 65 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_65_1 : PLift (cut 32 65 17 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_65_2 : PLift (rest 32 65 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_65 : Rows 32 65 66 := single (bind c_32_65_0.down (bind c_32_65_1.down c_32_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_91 : PLift (many 32 91 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_91 : Rows 32 91 92 := block c_32_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_96 : PLift (many 32 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_96 : Rows 32 96 97 := block c_32_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_100 : PLift (many 32 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_100 : Rows 32 100 101 := block c_32_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_1 : PLift (many 33 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_1 : Rows 33 1 2 := block c_33_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_14_0 : PLift (cut 33 14 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_14_1 : PLift (rest 33 14 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_14 : Rows 33 14 15 := single (bind c_33_14_0.down c_33_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_17_0 : PLift (cut 33 17 0 45 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_17_1 : PLift (rest 33 17 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_17 : Rows 33 17 18 := single (bind c_33_17_0.down c_33_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_28_0 : PLift (cut 33 28 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_28_1 : PLift (cut 33 28 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_28_2 : PLift (rest 33 28 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_28 : Rows 33 28 29 := single (bind c_33_28_0.down (bind c_33_28_1.down c_33_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_31_0 : PLift (cut 33 31 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_31_1 : PLift (cut 33 31 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_31_2 : PLift (rest 33 31 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_31 : Rows 33 31 32 := single (bind c_33_31_0.down (bind c_33_31_1.down c_33_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_42_0 : PLift (cut 33 42 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_42_1 : PLift (rest 33 42 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_42 : Rows 33 42 43 := single (bind c_33_42_0.down c_33_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_43_0 : PLift (cut 33 43 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_43_1 : PLift (rest 33 43 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_43 : Rows 33 43 44 := single (bind c_33_43_0.down c_33_43_1.down)

end KThree.SupportBatch3
