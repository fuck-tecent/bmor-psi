import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_0_0 : PLift (cut 20 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_0_1 : PLift (cut 20 0 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_0_2 : PLift (cut 20 0 15 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_0_3 : PLift (rest 20 0 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_0 : Rows 20 0 1 := single (bind c_20_0_0.down (bind c_20_0_1.down (bind c_20_0_2.down c_20_0_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_39_0 : PLift (cut 20 39 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_39_1 : PLift (cut 20 39 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_39_2 : PLift (cut 20 39 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_39_3 : PLift (rest 20 39 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_39 : Rows 20 39 40 := single (bind c_20_39_0.down (bind c_20_39_1.down (bind c_20_39_2.down c_20_39_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_3_0 : PLift (cut 21 3 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_3_1 : PLift (rest 21 3 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_3 : Rows 21 3 4 := single (bind c_21_3_0.down c_21_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_6_0 : PLift (cut 21 6 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_6_1 : PLift (cut 21 6 7 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_6_2 : PLift (cut 21 6 23 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_6_3 : PLift (rest 21 6 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_6 : Rows 21 6 7 := single (bind c_21_6_0.down (bind c_21_6_1.down (bind c_21_6_2.down c_21_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_53_0 : PLift (cut 21 53 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_53_1 : PLift (cut 21 53 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_53_2 : PLift (cut 21 53 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_53_3 : PLift (cut 21 53 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_53_4 : PLift (rest 21 53 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_53 : Rows 21 53 54 := single (bind c_21_53_0.down (bind c_21_53_1.down (bind c_21_53_2.down (bind c_21_53_3.down c_21_53_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_60 : PLift (many 21 60 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_60 : Rows 21 60 61 := block c_21_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_64 : PLift (many 21 64 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_64 : Rows 21 64 65 := block c_21_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_7 : PLift (many 22 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_7 : Rows 22 7 8 := block c_22_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_9 : PLift (many 22 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_9 : Rows 22 9 10 := block c_22_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_23_0 : PLift (cut 22 23 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_23_1 : PLift (cut 22 23 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_23_2 : PLift (rest 22 23 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_23 : Rows 22 23 24 := single (bind c_22_23_0.down (bind c_22_23_1.down c_22_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_30_0 : PLift (cut 22 30 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_30_1 : PLift (cut 22 30 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_30_2 : PLift (rest 22 30 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_30 : Rows 22 30 31 := single (bind c_22_30_0.down (bind c_22_30_1.down c_22_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_34_0 : PLift (cut 22 34 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_34_1 : PLift (cut 22 34 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_34_2 : PLift (cut 22 34 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_34_3 : PLift (rest 22 34 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_34 : Rows 22 34 35 := single (bind c_22_34_0.down (bind c_22_34_1.down (bind c_22_34_2.down c_22_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_75_0 : PLift (cut 22 75 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_75_1 : PLift (rest 22 75 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_75 : Rows 22 75 76 := single (bind c_22_75_0.down c_22_75_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_17_0 : PLift (cut 23 17 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_17_1 : PLift (cut 23 17 10 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_17_2 : PLift (rest 23 17 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_17 : Rows 23 17 18 := single (bind c_23_17_0.down (bind c_23_17_1.down c_23_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_31 : PLift (many 23 31 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_31 : Rows 23 31 33 := block c_23_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_45_0 : PLift (cut 23 45 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_45_1 : PLift (rest 23 45 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_45 : Rows 23 45 46 := single (bind c_23_45_0.down c_23_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_72 : PLift (many 23 72 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_72 : Rows 23 72 75 := block c_23_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_17_0 : PLift (cut 24 17 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_17_1 : PLift (cut 24 17 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_17_2 : PLift (cut 24 17 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_17_3 : PLift (rest 24 17 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_17 : Rows 24 17 18 := single (bind c_24_17_0.down (bind c_24_17_1.down (bind c_24_17_2.down c_24_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_18_0 : PLift (cut 24 18 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_18_1 : PLift (rest 24 18 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_18 : Rows 24 18 19 := single (bind c_24_18_0.down c_24_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_34_0 : PLift (cut 24 34 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_34_1 : PLift (rest 24 34 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_34 : Rows 24 34 35 := single (bind c_24_34_0.down c_24_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_63 : PLift (many 24 63 11 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_63 : Rows 24 63 74 := block c_24_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_74 : PLift (many 24 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_74 : Rows 24 74 75 := block c_24_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_6_0 : PLift (cut 25 6 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_6_1 : PLift (cut 25 6 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_6_2 : PLift (cut 25 6 12 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_6_3 : PLift (rest 25 6 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_6 : Rows 25 6 7 := single (bind c_25_6_0.down (bind c_25_6_1.down (bind c_25_6_2.down c_25_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_8_0 : PLift (cut 25 8 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_8_1 : PLift (cut 25 8 9 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_8_2 : PLift (cut 25 8 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_8_3 : PLift (rest 25 8 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_8 : Rows 25 8 9 := single (bind c_25_8_0.down (bind c_25_8_1.down (bind c_25_8_2.down c_25_8_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_17_0 : PLift (cut 25 17 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_17_1 : PLift (cut 25 17 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_17_2 : PLift (cut 25 17 26 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_17_3 : PLift (cut 25 17 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_17_4 : PLift (rest 25 17 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_17 : Rows 25 17 18 := single (bind c_25_17_0.down (bind c_25_17_1.down (bind c_25_17_2.down (bind c_25_17_3.down c_25_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_28_0 : PLift (cut 25 28 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_28_1 : PLift (cut 25 28 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_28_2 : PLift (cut 25 28 19 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_28_3 : PLift (rest 25 28 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_28 : Rows 25 28 29 := single (bind c_25_28_0.down (bind c_25_28_1.down (bind c_25_28_2.down c_25_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_56_0 : PLift (cut 25 56 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_56_1 : PLift (cut 25 56 9 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_56_2 : PLift (rest 25 56 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_56 : Rows 25 56 57 := single (bind c_25_56_0.down (bind c_25_56_1.down c_25_56_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_67_0 : PLift (cut 25 67 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_67_1 : PLift (cut 25 67 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_67_2 : PLift (rest 25 67 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_67 : Rows 25 67 68 := single (bind c_25_67_0.down (bind c_25_67_1.down c_25_67_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_5 : PLift (many 26 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_5 : Rows 26 5 6 := block c_26_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_18_0 : PLift (cut 26 18 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_18_1 : PLift (rest 26 18 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_18 : Rows 26 18 19 := single (bind c_26_18_0.down c_26_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_0 : PLift (cut 26 19 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_1 : PLift (cut 26 19 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_2 : PLift (cut 26 19 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_3 : PLift (cut 26 19 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_4 : PLift (cut 26 19 29 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_5 : PLift (cut 26 19 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_6 : PLift (cut 26 19 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_19_7 : PLift (rest 26 19 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_19 : Rows 26 19 20 := single (bind c_26_19_0.down (bind c_26_19_1.down (bind c_26_19_2.down (bind c_26_19_3.down (bind c_26_19_4.down (bind c_26_19_5.down (bind c_26_19_6.down c_26_19_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_28_0 : PLift (cut 26 28 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_28_1 : PLift (cut 26 28 26 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_28_2 : PLift (rest 26 28 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_28 : Rows 26 28 29 := single (bind c_26_28_0.down (bind c_26_28_1.down c_26_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_65_0 : PLift (cut 26 65 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_65_1 : PLift (rest 26 65 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_65 : Rows 26 65 66 := single (bind c_26_65_0.down c_26_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_89 : PLift (many 26 89 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_89 : Rows 26 89 91 := block c_26_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_100 : PLift (many 26 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_100 : Rows 26 100 101 := block c_26_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_106_0 : PLift (cut 26 106 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_106_1 : PLift (rest 26 106 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_106 : Rows 26 106 107 := single (bind c_26_106_0.down c_26_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_9_0 : PLift (cut 27 9 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_9_1 : PLift (rest 27 9 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_9 : Rows 27 9 10 := single (bind c_27_9_0.down c_27_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_19_0 : PLift (cut 27 19 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_19_1 : PLift (rest 27 19 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_19 : Rows 27 19 20 := single (bind c_27_19_0.down c_27_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_27_0 : PLift (cut 27 27 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_27_1 : PLift (cut 27 27 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_27_2 : PLift (cut 27 27 24 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_27_3 : PLift (cut 27 27 36 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_27_4 : PLift (rest 27 27 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_27 : Rows 27 27 28 := single (bind c_27_27_0.down (bind c_27_27_1.down (bind c_27_27_2.down (bind c_27_27_3.down c_27_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_28_0 : PLift (cut 27 28 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_28_1 : PLift (cut 27 28 10 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_28_2 : PLift (rest 27 28 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_28 : Rows 27 28 29 := single (bind c_27_28_0.down (bind c_27_28_1.down c_27_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_37_0 : PLift (cut 27 37 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_37_1 : PLift (cut 27 37 20 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_37_2 : PLift (rest 27 37 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_37 : Rows 27 37 38 := single (bind c_27_37_0.down (bind c_27_37_1.down c_27_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_40_0 : PLift (cut 27 40 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_40_1 : PLift (rest 27 40 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_40 : Rows 27 40 41 := single (bind c_27_40_0.down c_27_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_43_0 : PLift (cut 27 43 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_43_1 : PLift (rest 27 43 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_43 : Rows 27 43 44 := single (bind c_27_43_0.down c_27_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_53_0 : PLift (cut 27 53 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_53_1 : PLift (rest 27 53 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_53 : Rows 27 53 54 := single (bind c_27_53_0.down c_27_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_100 : PLift (many 27 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_100 : Rows 27 100 101 := block c_27_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_101_0 : PLift (cut 27 101 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_101_1 : PLift (rest 27 101 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_101 : Rows 27 101 102 := single (bind c_27_101_0.down c_27_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_105 : PLift (many 27 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_105 : Rows 27 105 106 := block c_27_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_4_0 : PLift (cut 28 4 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_4_1 : PLift (cut 28 4 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_4_2 : PLift (cut 28 4 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_4_3 : PLift (cut 28 4 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_4_4 : PLift (cut 28 4 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_4_5 : PLift (cut 28 4 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_4_6 : PLift (rest 28 4 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_4 : Rows 28 4 5 := single (bind c_28_4_0.down (bind c_28_4_1.down (bind c_28_4_2.down (bind c_28_4_3.down (bind c_28_4_4.down (bind c_28_4_5.down c_28_4_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_20_0 : PLift (cut 28 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_20_1 : PLift (cut 28 20 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_20_2 : PLift (cut 28 20 19 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_20_3 : PLift (cut 28 20 34 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_20_4 : PLift (cut 28 20 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_20_5 : PLift (rest 28 20 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_20 : Rows 28 20 21 := single (bind c_28_20_0.down (bind c_28_20_1.down (bind c_28_20_2.down (bind c_28_20_3.down (bind c_28_20_4.down c_28_20_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_25_0 : PLift (cut 28 25 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_25_1 : PLift (cut 28 25 8 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_25_2 : PLift (rest 28 25 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_25 : Rows 28 25 26 := single (bind c_28_25_0.down (bind c_28_25_1.down c_28_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_0 : PLift (cut 28 37 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_1 : PLift (cut 28 37 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_2 : PLift (cut 28 37 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_3 : PLift (cut 28 37 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_4 : PLift (cut 28 37 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_5 : PLift (cut 28 37 33 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_6 : PLift (cut 28 37 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_37_7 : PLift (rest 28 37 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_37 : Rows 28 37 38 := single (bind c_28_37_0.down (bind c_28_37_1.down (bind c_28_37_2.down (bind c_28_37_3.down (bind c_28_37_4.down (bind c_28_37_5.down (bind c_28_37_6.down c_28_37_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_44_0 : PLift (cut 28 44 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_44_1 : PLift (rest 28 44 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_44 : Rows 28 44 45 := single (bind c_28_44_0.down c_28_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_57_0 : PLift (cut 28 57 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_57_1 : PLift (cut 28 57 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_57_2 : PLift (cut 28 57 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_57_3 : PLift (rest 28 57 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_57 : Rows 28 57 58 := single (bind c_28_57_0.down (bind c_28_57_1.down (bind c_28_57_2.down c_28_57_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_67_0 : PLift (cut 28 67 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_67_1 : PLift (cut 28 67 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_67_2 : PLift (cut 28 67 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_67_3 : PLift (rest 28 67 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_67 : Rows 28 67 68 := single (bind c_28_67_0.down (bind c_28_67_1.down (bind c_28_67_2.down c_28_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_94 : PLift (many 28 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_94 : Rows 28 94 95 := block c_28_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_102 : PLift (many 28 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_102 : Rows 28 102 103 := block c_28_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_111 : PLift (many 28 111 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_111 : Rows 28 111 112 := block c_28_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_12_0 : PLift (cut 29 12 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_12_1 : PLift (cut 29 12 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_12_2 : PLift (rest 29 12 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_12 : Rows 29 12 13 := single (bind c_29_12_0.down (bind c_29_12_1.down c_29_12_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_40_0 : PLift (cut 29 40 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_40_1 : PLift (cut 29 40 23 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_40_2 : PLift (rest 29 40 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_40 : Rows 29 40 41 := single (bind c_29_40_0.down (bind c_29_40_1.down c_29_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_61_0 : PLift (cut 29 61 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_61_1 : PLift (rest 29 61 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_61 : Rows 29 61 62 := single (bind c_29_61_0.down c_29_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_95_0 : PLift (cut 29 95 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_95_1 : PLift (rest 29 95 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_95 : Rows 29 95 96 := single (bind c_29_95_0.down c_29_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_4_0 : PLift (cut 30 4 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_4_1 : PLift (cut 30 4 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_4_2 : PLift (cut 30 4 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_4_3 : PLift (cut 30 4 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_4_4 : PLift (rest 30 4 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_4 : Rows 30 4 5 := single (bind c_30_4_0.down (bind c_30_4_1.down (bind c_30_4_2.down (bind c_30_4_3.down c_30_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_18_0 : PLift (cut 30 18 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_18_1 : PLift (rest 30 18 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_18 : Rows 30 18 19 := single (bind c_30_18_0.down c_30_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_25_0 : PLift (cut 30 25 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_25_1 : PLift (cut 30 25 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_25_2 : PLift (cut 30 25 20 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_25_3 : PLift (rest 30 25 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_25 : Rows 30 25 26 := single (bind c_30_25_0.down (bind c_30_25_1.down (bind c_30_25_2.down c_30_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_28 : PLift (many 30 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_28 : Rows 30 28 29 := block c_30_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_30_0 : PLift (cut 30 30 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_30_1 : PLift (cut 30 30 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_30_2 : PLift (cut 30 30 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_30_3 : PLift (rest 30 30 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_30 : Rows 30 30 31 := single (bind c_30_30_0.down (bind c_30_30_1.down (bind c_30_30_2.down c_30_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_0 : PLift (cut 30 31 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_1 : PLift (cut 30 31 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_2 : PLift (cut 30 31 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_3 : PLift (cut 30 31 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_4 : PLift (cut 30 31 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_5 : PLift (cut 30 31 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_6 : PLift (cut 30 31 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_7 : PLift (cut 30 31 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_8 : PLift (cut 30 31 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_31_9 : PLift (rest 30 31 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_31 : Rows 30 31 32 := single (bind c_30_31_0.down (bind c_30_31_1.down (bind c_30_31_2.down (bind c_30_31_3.down (bind c_30_31_4.down (bind c_30_31_5.down (bind c_30_31_6.down (bind c_30_31_7.down (bind c_30_31_8.down c_30_31_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_50_0 : PLift (cut 30 50 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_50_1 : PLift (cut 30 50 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_50_2 : PLift (cut 30 50 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_50_3 : PLift (cut 30 50 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_50_4 : PLift (rest 30 50 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_50 : Rows 30 50 51 := single (bind c_30_50_0.down (bind c_30_50_1.down (bind c_30_50_2.down (bind c_30_50_3.down c_30_50_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_73_0 : PLift (cut 30 73 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_73_1 : PLift (cut 30 73 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_73_2 : PLift (cut 30 73 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_73_3 : PLift (cut 30 73 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_73_4 : PLift (cut 30 73 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_73_5 : PLift (cut 30 73 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_73_6 : PLift (rest 30 73 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_73 : Rows 30 73 74 := single (bind c_30_73_0.down (bind c_30_73_1.down (bind c_30_73_2.down (bind c_30_73_3.down (bind c_30_73_4.down (bind c_30_73_5.down c_30_73_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_0 : PLift (cut 30 75 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_1 : PLift (cut 30 75 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_2 : PLift (cut 30 75 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_3 : PLift (cut 30 75 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_4 : PLift (cut 30 75 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_5 : PLift (cut 30 75 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_6 : PLift (cut 30 75 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_7 : PLift (cut 30 75 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_8 : PLift (cut 30 75 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_9 : PLift (cut 30 75 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_75_10 : PLift (rest 30 75 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_75 : Rows 30 75 76 := single (bind c_30_75_0.down (bind c_30_75_1.down (bind c_30_75_2.down (bind c_30_75_3.down (bind c_30_75_4.down (bind c_30_75_5.down (bind c_30_75_6.down (bind c_30_75_7.down (bind c_30_75_8.down (bind c_30_75_9.down c_30_75_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_106_0 : PLift (cut 30 106 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_106_1 : PLift (cut 30 106 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_106_2 : PLift (rest 30 106 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_106 : Rows 30 106 107 := single (bind c_30_106_0.down (bind c_30_106_1.down c_30_106_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_113_0 : PLift (cut 30 113 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_113_1 : PLift (rest 30 113 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_113 : Rows 30 113 114 := single (bind c_30_113_0.down c_30_113_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_114 : PLift (many 30 114 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_114 : Rows 30 114 152 := block c_30_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_41_0 : PLift (cut 31 41 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_41_1 : PLift (cut 31 41 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_41_2 : PLift (cut 31 41 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_41_3 : PLift (cut 31 41 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_41_4 : PLift (cut 31 41 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_41_5 : PLift (rest 31 41 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_41 : Rows 31 41 42 := single (bind c_31_41_0.down (bind c_31_41_1.down (bind c_31_41_2.down (bind c_31_41_3.down (bind c_31_41_4.down c_31_41_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_61_0 : PLift (cut 31 61 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_61_1 : PLift (rest 31 61 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_61 : Rows 31 61 62 := single (bind c_31_61_0.down c_31_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_104_0 : PLift (cut 31 104 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_104_1 : PLift (rest 31 104 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_104 : Rows 31 104 105 := single (bind c_31_104_0.down c_31_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_2_0 : PLift (cut 32 2 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_2_1 : PLift (cut 32 2 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_2_2 : PLift (cut 32 2 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_2_3 : PLift (rest 32 2 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_2 : Rows 32 2 3 := single (bind c_32_2_0.down (bind c_32_2_1.down (bind c_32_2_2.down c_32_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_8 : PLift (many 32 8 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_8 : Rows 32 8 10 := block c_32_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_18_0 : PLift (cut 32 18 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_18_1 : PLift (cut 32 18 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_18_2 : PLift (cut 32 18 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_18_3 : PLift (cut 32 18 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_18_4 : PLift (cut 32 18 32 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_18_5 : PLift (rest 32 18 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_18 : Rows 32 18 19 := single (bind c_32_18_0.down (bind c_32_18_1.down (bind c_32_18_2.down (bind c_32_18_3.down (bind c_32_18_4.down c_32_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_32_0 : PLift (cut 32 32 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_32_1 : PLift (cut 32 32 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_32_2 : PLift (cut 32 32 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_32_3 : PLift (cut 32 32 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_32_4 : PLift (cut 32 32 28 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_32_5 : PLift (rest 32 32 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_32 : Rows 32 32 33 := single (bind c_32_32_0.down (bind c_32_32_1.down (bind c_32_32_2.down (bind c_32_32_3.down (bind c_32_32_4.down c_32_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_33_0 : PLift (cut 32 33 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_33_1 : PLift (cut 32 33 26 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_33_2 : PLift (rest 32 33 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_33 : Rows 32 33 34 := single (bind c_32_33_0.down (bind c_32_33_1.down c_32_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_41 : PLift (many 32 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_41 : Rows 32 41 42 := block c_32_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_63_0 : PLift (cut 32 63 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_63_1 : PLift (cut 32 63 28 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_63_2 : PLift (rest 32 63 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_63 : Rows 32 63 64 := single (bind c_32_63_0.down (bind c_32_63_1.down c_32_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_101_0 : PLift (cut 32 101 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_101_1 : PLift (rest 32 101 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_101 : Rows 32 101 102 := single (bind c_32_101_0.down c_32_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_103 : PLift (many 32 103 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_103 : Rows 32 103 104 := block c_32_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_11_0 : PLift (cut 33 11 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_11_1 : PLift (rest 33 11 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_11 : Rows 33 11 12 := single (bind c_33_11_0.down c_33_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_18_0 : PLift (cut 33 18 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_18_1 : PLift (cut 33 18 13 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_18_2 : PLift (rest 33 18 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_18 : Rows 33 18 19 := single (bind c_33_18_0.down (bind c_33_18_1.down c_33_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_44 : PLift (many 33 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_44 : Rows 33 44 45 := block c_33_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_51 : PLift (many 33 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_51 : Rows 33 51 52 := block c_33_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_73_0 : PLift (cut 33 73 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_73_1 : PLift (cut 33 73 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_73_2 : PLift (cut 33 73 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_73_3 : PLift (cut 33 73 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_73_4 : PLift (rest 33 73 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_73 : Rows 33 73 74 := single (bind c_33_73_0.down (bind c_33_73_1.down (bind c_33_73_2.down (bind c_33_73_3.down c_33_73_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_87 : PLift (many 33 87 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_87 : Rows 33 87 88 := block c_33_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_106 : PLift (many 33 106 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_106 : Rows 33 106 108 := block c_33_106.down

end KThree.SupportBatch3
