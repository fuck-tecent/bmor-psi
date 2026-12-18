import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_10_0 : PLift (cut 20 10 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_10_1 : PLift (cut 20 10 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_10_2 : PLift (rest 20 10 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_10 : Rows 20 10 11 := single (bind c_20_10_0.down (bind c_20_10_1.down c_20_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_25_0 : PLift (cut 20 25 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_25_1 : PLift (rest 20 25 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_25 : Rows 20 25 26 := single (bind c_20_25_0.down c_20_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_30_0 : PLift (cut 20 30 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_30_1 : PLift (rest 20 30 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_30 : Rows 20 30 31 := single (bind c_20_30_0.down c_20_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_34_0 : PLift (cut 20 34 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_34_1 : PLift (rest 20 34 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_34 : Rows 20 34 35 := single (bind c_20_34_0.down c_20_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_35 : PLift (many 20 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_35 : Rows 20 35 36 := block c_20_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_44_0 : PLift (cut 20 44 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_44_1 : PLift (cut 20 44 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_44_2 : PLift (cut 20 44 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_44_3 : PLift (rest 20 44 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_44 : Rows 20 44 45 := single (bind c_20_44_0.down (bind c_20_44_1.down (bind c_20_44_2.down c_20_44_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_7 : PLift (many 21 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_7 : Rows 21 7 8 := block c_21_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_18_0 : PLift (cut 21 18 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_18_1 : PLift (cut 21 18 11 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_18_2 : PLift (rest 21 18 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_18 : Rows 21 18 19 := single (bind c_21_18_0.down (bind c_21_18_1.down c_21_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_39_0 : PLift (cut 21 39 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_39_1 : PLift (cut 21 39 10 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_39_2 : PLift (cut 21 39 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_39_3 : PLift (rest 21 39 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_39 : Rows 21 39 40 := single (bind c_21_39_0.down (bind c_21_39_1.down (bind c_21_39_2.down c_21_39_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_27_0 : PLift (cut 22 27 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_27_1 : PLift (cut 22 27 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_27_2 : PLift (rest 22 27 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_27 : Rows 22 27 28 := single (bind c_22_27_0.down (bind c_22_27_1.down c_22_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_38_0 : PLift (cut 22 38 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_38_1 : PLift (cut 22 38 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_38_2 : PLift (rest 22 38 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_38 : Rows 22 38 39 := single (bind c_22_38_0.down (bind c_22_38_1.down c_22_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_61 : PLift (many 22 61 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_61 : Rows 22 61 64 := block c_22_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_5_0 : PLift (cut 23 5 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_5_1 : PLift (rest 23 5 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_5 : Rows 23 5 6 := single (bind c_23_5_0.down c_23_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_5_0 : PLift (cut 24 5 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_5_1 : PLift (rest 24 5 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_5 : Rows 24 5 6 := single (bind c_24_5_0.down c_24_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_13_0 : PLift (cut 24 13 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_13_1 : PLift (rest 24 13 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_13 : Rows 24 13 14 := single (bind c_24_13_0.down c_24_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_16_0 : PLift (cut 24 16 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_16_1 : PLift (cut 24 16 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_16_2 : PLift (cut 24 16 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_16_3 : PLift (rest 24 16 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_16 : Rows 24 16 17 := single (bind c_24_16_0.down (bind c_24_16_1.down (bind c_24_16_2.down c_24_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_36_0 : PLift (cut 24 36 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_36_1 : PLift (cut 24 36 17 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_36_2 : PLift (rest 24 36 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_36 : Rows 24 36 37 := single (bind c_24_36_0.down (bind c_24_36_1.down c_24_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_0_0 : PLift (cut 25 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_0_1 : PLift (cut 25 0 9 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_0_2 : PLift (rest 25 0 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_0 : Rows 25 0 1 := single (bind c_25_0_0.down (bind c_25_0_1.down c_25_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_4_0 : PLift (cut 25 4 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_4_1 : PLift (cut 25 4 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_4_2 : PLift (cut 25 4 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_4_3 : PLift (rest 25 4 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_4 : Rows 25 4 5 := single (bind c_25_4_0.down (bind c_25_4_1.down (bind c_25_4_2.down c_25_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_31_0 : PLift (cut 25 31 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_31_1 : PLift (cut 25 31 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_31_2 : PLift (cut 25 31 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_31_3 : PLift (cut 25 31 23 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_31_4 : PLift (rest 25 31 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_31 : Rows 25 31 32 := single (bind c_25_31_0.down (bind c_25_31_1.down (bind c_25_31_2.down (bind c_25_31_3.down c_25_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_35_0 : PLift (cut 25 35 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_35_1 : PLift (cut 25 35 19 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_35_2 : PLift (cut 25 35 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_35_3 : PLift (rest 25 35 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_35 : Rows 25 35 36 := single (bind c_25_35_0.down (bind c_25_35_1.down (bind c_25_35_2.down c_25_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_55_0 : PLift (cut 25 55 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_55_1 : PLift (cut 25 55 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_55_2 : PLift (rest 25 55 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_55 : Rows 25 55 56 := single (bind c_25_55_0.down (bind c_25_55_1.down c_25_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_105 : PLift (many 25 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_105 : Rows 25 105 106 := block c_25_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_24_0 : PLift (cut 26 24 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_24_1 : PLift (cut 26 24 26 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_24_2 : PLift (rest 26 24 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_24 : Rows 26 24 25 := single (bind c_26_24_0.down (bind c_26_24_1.down c_26_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_29_0 : PLift (cut 26 29 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_29_1 : PLift (cut 26 29 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_29_2 : PLift (cut 26 29 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_29_3 : PLift (rest 26 29 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_29 : Rows 26 29 30 := single (bind c_26_29_0.down (bind c_26_29_1.down (bind c_26_29_2.down c_26_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_34_0 : PLift (cut 26 34 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_34_1 : PLift (cut 26 34 10 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_34_2 : PLift (rest 26 34 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_34 : Rows 26 34 35 := single (bind c_26_34_0.down (bind c_26_34_1.down c_26_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_45_0 : PLift (cut 26 45 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_45_1 : PLift (cut 26 45 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_45_2 : PLift (cut 26 45 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_45_3 : PLift (cut 26 45 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_45_4 : PLift (cut 26 45 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_45_5 : PLift (rest 26 45 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_45 : Rows 26 45 46 := single (bind c_26_45_0.down (bind c_26_45_1.down (bind c_26_45_2.down (bind c_26_45_3.down (bind c_26_45_4.down c_26_45_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_76_0 : PLift (cut 26 76 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_76_1 : PLift (rest 26 76 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_76 : Rows 26 76 77 := single (bind c_26_76_0.down c_26_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_93 : PLift (many 26 93 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_93 : Rows 26 93 96 := block c_26_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_105_0 : PLift (cut 26 105 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_105_1 : PLift (rest 26 105 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_105 : Rows 26 105 106 := single (bind c_26_105_0.down c_26_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_8_0 : PLift (cut 27 8 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_8_1 : PLift (rest 27 8 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_8 : Rows 27 8 9 := single (bind c_27_8_0.down c_27_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_21_0 : PLift (cut 27 21 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_21_1 : PLift (cut 27 21 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_21_2 : PLift (cut 27 21 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_21_3 : PLift (cut 27 21 19 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_21_4 : PLift (rest 27 21 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_21 : Rows 27 21 22 := single (bind c_27_21_0.down (bind c_27_21_1.down (bind c_27_21_2.down (bind c_27_21_3.down c_27_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_23_0 : PLift (cut 27 23 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_23_1 : PLift (rest 27 23 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_23 : Rows 27 23 24 := single (bind c_27_23_0.down c_27_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_62_0 : PLift (cut 27 62 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_62_1 : PLift (rest 27 62 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_62 : Rows 27 62 63 := single (bind c_27_62_0.down c_27_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_69_0 : PLift (cut 27 69 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_69_1 : PLift (cut 27 69 11 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_69_2 : PLift (rest 27 69 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_69 : Rows 27 69 70 := single (bind c_27_69_0.down (bind c_27_69_1.down c_27_69_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_73 : PLift (many 27 73 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_73 : Rows 27 73 74 := block c_27_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_74 : PLift (many 27 74 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_74 : Rows 27 74 75 := block c_27_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_77 : PLift (many 27 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_77 : Rows 27 77 78 := block c_27_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_79 : PLift (many 27 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_79 : Rows 27 79 81 := block c_27_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_84 : PLift (many 27 84 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_84 : Rows 27 84 87 := block c_27_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_90 : PLift (many 27 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_90 : Rows 27 90 91 := block c_27_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_103 : PLift (many 27 103 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_103 : Rows 27 103 105 := block c_27_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_3 : PLift (many 28 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_3 : Rows 28 3 4 := block c_28_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_12_0 : PLift (cut 28 12 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_12_1 : PLift (cut 28 12 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_12_2 : PLift (cut 28 12 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_12_3 : PLift (cut 28 12 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_12_4 : PLift (cut 28 12 21 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_12_5 : PLift (cut 28 12 36 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_12_6 : PLift (rest 28 12 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_12 : Rows 28 12 13 := single (bind c_28_12_0.down (bind c_28_12_1.down (bind c_28_12_2.down (bind c_28_12_3.down (bind c_28_12_4.down (bind c_28_12_5.down c_28_12_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_13_0 : PLift (cut 28 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_13_1 : PLift (cut 28 13 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_13_2 : PLift (cut 28 13 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_13_3 : PLift (cut 28 13 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_13_4 : PLift (cut 28 13 22 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_13_5 : PLift (cut 28 13 34 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_13_6 : PLift (rest 28 13 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_13 : Rows 28 13 14 := single (bind c_28_13_0.down (bind c_28_13_1.down (bind c_28_13_2.down (bind c_28_13_3.down (bind c_28_13_4.down (bind c_28_13_5.down c_28_13_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_36_0 : PLift (cut 28 36 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_36_1 : PLift (cut 28 36 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_36_2 : PLift (cut 28 36 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_36_3 : PLift (cut 28 36 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_36_4 : PLift (cut 28 36 31 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_36_5 : PLift (rest 28 36 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_36 : Rows 28 36 37 := single (bind c_28_36_0.down (bind c_28_36_1.down (bind c_28_36_2.down (bind c_28_36_3.down (bind c_28_36_4.down c_28_36_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_45_0 : PLift (cut 28 45 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_45_1 : PLift (rest 28 45 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_45 : Rows 28 45 46 := single (bind c_28_45_0.down c_28_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_50_0 : PLift (cut 28 50 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_50_1 : PLift (rest 28 50 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_50 : Rows 28 50 51 := single (bind c_28_50_0.down c_28_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_64_0 : PLift (cut 28 64 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_64_1 : PLift (cut 28 64 4 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_64_2 : PLift (cut 28 64 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_64_3 : PLift (rest 28 64 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_64 : Rows 28 64 65 := single (bind c_28_64_0.down (bind c_28_64_1.down (bind c_28_64_2.down c_28_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_73_0 : PLift (cut 28 73 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_73_1 : PLift (cut 28 73 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_73_2 : PLift (rest 28 73 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_73 : Rows 28 73 74 := single (bind c_28_73_0.down (bind c_28_73_1.down c_28_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_84 : PLift (many 28 84 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_84 : Rows 28 84 88 := block c_28_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_93 : PLift (many 28 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_93 : Rows 28 93 94 := block c_28_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_100 : PLift (many 28 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_100 : Rows 28 100 101 := block c_28_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_108 : PLift (many 28 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_108 : Rows 28 108 109 := block c_28_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_71_0 : PLift (cut 29 71 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_71_1 : PLift (cut 29 71 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_71_2 : PLift (rest 29 71 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_71 : Rows 29 71 72 := single (bind c_29_71_0.down (bind c_29_71_1.down c_29_71_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_106_0 : PLift (cut 29 106 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_106_1 : PLift (rest 29 106 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_106 : Rows 29 106 107 := single (bind c_29_106_0.down c_29_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_5_0 : PLift (cut 30 5 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_5_1 : PLift (cut 30 5 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_5_2 : PLift (cut 30 5 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_5_3 : PLift (cut 30 5 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_5_4 : PLift (cut 30 5 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_5_5 : PLift (rest 30 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_5 : Rows 30 5 6 := single (bind c_30_5_0.down (bind c_30_5_1.down (bind c_30_5_2.down (bind c_30_5_3.down (bind c_30_5_4.down c_30_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_40_0 : PLift (cut 30 40 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_40_1 : PLift (cut 30 40 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_40_2 : PLift (cut 30 40 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_40_3 : PLift (cut 30 40 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_40_4 : PLift (cut 30 40 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_40_5 : PLift (cut 30 40 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_40_6 : PLift (rest 30 40 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_40 : Rows 30 40 41 := single (bind c_30_40_0.down (bind c_30_40_1.down (bind c_30_40_2.down (bind c_30_40_3.down (bind c_30_40_4.down (bind c_30_40_5.down c_30_40_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_47 : PLift (many 30 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_47 : Rows 30 47 48 := block c_30_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_64_0 : PLift (cut 30 64 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_64_1 : PLift (rest 30 64 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_64 : Rows 30 64 65 := single (bind c_30_64_0.down c_30_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_0 : PLift (cut 30 68 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_1 : PLift (cut 30 68 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_2 : PLift (cut 30 68 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_3 : PLift (cut 30 68 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_4 : PLift (cut 30 68 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_5 : PLift (cut 30 68 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_6 : PLift (cut 30 68 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_7 : PLift (cut 30 68 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_68_8 : PLift (rest 30 68 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_68 : Rows 30 68 69 := single (bind c_30_68_0.down (bind c_30_68_1.down (bind c_30_68_2.down (bind c_30_68_3.down (bind c_30_68_4.down (bind c_30_68_5.down (bind c_30_68_6.down (bind c_30_68_7.down c_30_68_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_89_0 : PLift (cut 30 89 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_89_1 : PLift (cut 30 89 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_89_2 : PLift (rest 30 89 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_89 : Rows 30 89 90 := single (bind c_30_89_0.down (bind c_30_89_1.down c_30_89_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_107_0 : PLift (cut 30 107 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_107_1 : PLift (rest 30 107 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_107 : Rows 30 107 108 := single (bind c_30_107_0.down c_30_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_11_0 : PLift (cut 31 11 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_11_1 : PLift (cut 31 11 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_11_2 : PLift (cut 31 11 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_11_3 : PLift (cut 31 11 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_11_4 : PLift (cut 31 11 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_11_5 : PLift (cut 31 11 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_11_6 : PLift (rest 31 11 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_11 : Rows 31 11 12 := single (bind c_31_11_0.down (bind c_31_11_1.down (bind c_31_11_2.down (bind c_31_11_3.down (bind c_31_11_4.down (bind c_31_11_5.down c_31_11_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_18_0 : PLift (cut 31 18 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_18_1 : PLift (cut 31 18 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_18_2 : PLift (cut 31 18 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_18_3 : PLift (cut 31 18 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_18_4 : PLift (cut 31 18 31 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_18_5 : PLift (rest 31 18 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_18 : Rows 31 18 19 := single (bind c_31_18_0.down (bind c_31_18_1.down (bind c_31_18_2.down (bind c_31_18_3.down (bind c_31_18_4.down c_31_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_29 : PLift (many 31 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_29 : Rows 31 29 30 := block c_31_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_0 : PLift (cut 31 45 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_1 : PLift (cut 31 45 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_2 : PLift (cut 31 45 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_3 : PLift (cut 31 45 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_4 : PLift (cut 31 45 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_5 : PLift (cut 31 45 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_6 : PLift (cut 31 45 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_7 : PLift (cut 31 45 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_8 : PLift (cut 31 45 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_45_9 : PLift (rest 31 45 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_45 : Rows 31 45 46 := single (bind c_31_45_0.down (bind c_31_45_1.down (bind c_31_45_2.down (bind c_31_45_3.down (bind c_31_45_4.down (bind c_31_45_5.down (bind c_31_45_6.down (bind c_31_45_7.down (bind c_31_45_8.down c_31_45_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_55_0 : PLift (cut 31 55 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_55_1 : PLift (cut 31 55 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_55_2 : PLift (cut 31 55 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_55_3 : PLift (cut 31 55 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_55_4 : PLift (rest 31 55 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_55 : Rows 31 55 56 := single (bind c_31_55_0.down (bind c_31_55_1.down (bind c_31_55_2.down (bind c_31_55_3.down c_31_55_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_69_0 : PLift (cut 31 69 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_69_1 : PLift (cut 31 69 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_69_2 : PLift (cut 31 69 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_69_3 : PLift (cut 31 69 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_69_4 : PLift (cut 31 69 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_69_5 : PLift (rest 31 69 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_69 : Rows 31 69 70 := single (bind c_31_69_0.down (bind c_31_69_1.down (bind c_31_69_2.down (bind c_31_69_3.down (bind c_31_69_4.down c_31_69_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_0 : PLift (cut 31 73 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_1 : PLift (cut 31 73 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_2 : PLift (cut 31 73 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_3 : PLift (cut 31 73 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_4 : PLift (cut 31 73 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_5 : PLift (cut 31 73 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_6 : PLift (cut 31 73 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_7 : PLift (cut 31 73 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_8 : PLift (cut 31 73 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_9 : PLift (cut 31 73 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_10 : PLift (cut 31 73 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_11 : PLift (cut 31 73 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_73_12 : PLift (rest 31 73 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_73 : Rows 31 73 74 := single (bind c_31_73_0.down (bind c_31_73_1.down (bind c_31_73_2.down (bind c_31_73_3.down (bind c_31_73_4.down (bind c_31_73_5.down (bind c_31_73_6.down (bind c_31_73_7.down (bind c_31_73_8.down (bind c_31_73_9.down (bind c_31_73_10.down (bind c_31_73_11.down c_31_73_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_90_0 : PLift (cut 31 90 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_90_1 : PLift (cut 31 90 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_90_2 : PLift (cut 31 90 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_90_3 : PLift (rest 31 90 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_90 : Rows 31 90 91 := single (bind c_31_90_0.down (bind c_31_90_1.down (bind c_31_90_2.down c_31_90_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_97_0 : PLift (cut 31 97 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_97_1 : PLift (cut 31 97 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_97_2 : PLift (cut 31 97 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_97_3 : PLift (cut 31 97 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_97_4 : PLift (rest 31 97 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_97 : Rows 31 97 98 := single (bind c_31_97_0.down (bind c_31_97_1.down (bind c_31_97_2.down (bind c_31_97_3.down c_31_97_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_113_0 : PLift (cut 31 113 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_113_1 : PLift (cut 31 113 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_113_2 : PLift (rest 31 113 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_113 : Rows 31 113 114 := single (bind c_31_113_0.down (bind c_31_113_1.down c_31_113_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_20_0 : PLift (cut 32 20 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_20_1 : PLift (cut 32 20 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_20_2 : PLift (cut 32 20 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_20_3 : PLift (rest 32 20 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_20 : Rows 32 20 21 := single (bind c_32_20_0.down (bind c_32_20_1.down (bind c_32_20_2.down c_32_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_49_0 : PLift (cut 32 49 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_49_1 : PLift (rest 32 49 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_49 : Rows 32 49 50 := single (bind c_32_49_0.down c_32_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_59_0 : PLift (cut 32 59 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_59_1 : PLift (rest 32 59 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_59 : Rows 32 59 60 := single (bind c_32_59_0.down c_32_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_68_0 : PLift (cut 32 68 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_68_1 : PLift (cut 32 68 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_68_2 : PLift (rest 32 68 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_68 : Rows 32 68 69 := single (bind c_32_68_0.down (bind c_32_68_1.down c_32_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_70_0 : PLift (cut 32 70 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_70_1 : PLift (cut 32 70 16 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_70_2 : PLift (rest 32 70 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_70 : Rows 32 70 71 := single (bind c_32_70_0.down (bind c_32_70_1.down c_32_70_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_72_0 : PLift (cut 32 72 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_72_1 : PLift (cut 32 72 9 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_72_2 : PLift (cut 32 72 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_72_3 : PLift (cut 32 72 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_72_4 : PLift (rest 32 72 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_72 : Rows 32 72 73 := single (bind c_32_72_0.down (bind c_32_72_1.down (bind c_32_72_2.down (bind c_32_72_3.down c_32_72_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_74_0 : PLift (cut 32 74 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_74_1 : PLift (cut 32 74 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_74_2 : PLift (cut 32 74 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_74_3 : PLift (cut 32 74 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_74_4 : PLift (cut 32 74 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_74_5 : PLift (rest 32 74 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_74 : Rows 32 74 75 := single (bind c_32_74_0.down (bind c_32_74_1.down (bind c_32_74_2.down (bind c_32_74_3.down (bind c_32_74_4.down c_32_74_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_85 : PLift (many 32 85 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_85 : Rows 32 85 88 := block c_32_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_94 : PLift (many 32 94 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_94 : Rows 32 94 96 := block c_32_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_102_0 : PLift (cut 32 102 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_102_1 : PLift (rest 32 102 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_102 : Rows 32 102 103 := single (bind c_32_102_0.down c_32_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_2_0 : PLift (cut 33 2 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_2_1 : PLift (rest 33 2 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_2 : Rows 33 2 3 := single (bind c_33_2_0.down c_33_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_4_0 : PLift (cut 33 4 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_4_1 : PLift (rest 33 4 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_4 : Rows 33 4 5 := single (bind c_33_4_0.down c_33_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_9_0 : PLift (cut 33 9 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_9_1 : PLift (rest 33 9 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_9 : Rows 33 9 10 := single (bind c_33_9_0.down c_33_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_10 : PLift (many 33 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_10 : Rows 33 10 11 := block c_33_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_21_0 : PLift (cut 33 21 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_21_1 : PLift (rest 33 21 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_21 : Rows 33 21 22 := single (bind c_33_21_0.down c_33_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_62_0 : PLift (cut 33 62 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_62_1 : PLift (cut 33 62 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_62_2 : PLift (rest 33 62 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_62 : Rows 33 62 63 := single (bind c_33_62_0.down (bind c_33_62_1.down c_33_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_65 : PLift (many 33 65 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_65 : Rows 33 65 66 := block c_33_65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_76 : PLift (many 33 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_76 : Rows 33 76 77 := block c_33_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_111 : PLift (many 33 111 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_111 : Rows 33 111 150 := block c_33_111.down

end KThree.SupportBatch3
