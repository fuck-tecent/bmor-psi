import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_3_0 : PLift (cut 20 3 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_3_1 : PLift (rest 20 3 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_3 : Rows 20 3 4 := single (bind c_20_3_0.down c_20_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_14_0 : PLift (cut 21 14 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_14_1 : PLift (cut 21 14 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_14_2 : PLift (rest 21 14 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_14 : Rows 21 14 15 := single (bind c_21_14_0.down (bind c_21_14_1.down c_21_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_19_0 : PLift (cut 21 19 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_19_1 : PLift (cut 21 19 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_19_2 : PLift (cut 21 19 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_19_3 : PLift (cut 21 19 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_19_4 : PLift (cut 21 19 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_19_5 : PLift (cut 21 19 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_19_6 : PLift (rest 21 19 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_19 : Rows 21 19 20 := single (bind c_21_19_0.down (bind c_21_19_1.down (bind c_21_19_2.down (bind c_21_19_3.down (bind c_21_19_4.down (bind c_21_19_5.down c_21_19_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_26_0 : PLift (cut 21 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_26_1 : PLift (cut 21 26 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_26_2 : PLift (rest 21 26 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_26 : Rows 21 26 27 := single (bind c_21_26_0.down (bind c_21_26_1.down c_21_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_36_0 : PLift (cut 21 36 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_36_1 : PLift (cut 21 36 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_36_2 : PLift (rest 21 36 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_36 : Rows 21 36 37 := single (bind c_21_36_0.down (bind c_21_36_1.down c_21_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_44 : PLift (many 21 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_44 : Rows 21 44 45 := block c_21_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_47_0 : PLift (cut 21 47 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_47_1 : PLift (rest 21 47 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_47 : Rows 21 47 48 := single (bind c_21_47_0.down c_21_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_50 : PLift (many 21 50 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_50 : Rows 21 50 52 := block c_21_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_76 : PLift (many 21 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_76 : Rows 21 76 77 := block c_21_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_10_0 : PLift (cut 22 10 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_10_1 : PLift (cut 22 10 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_10_2 : PLift (cut 22 10 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_10_3 : PLift (cut 22 10 28 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_10_4 : PLift (rest 22 10 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_10 : Rows 22 10 11 := single (bind c_22_10_0.down (bind c_22_10_1.down (bind c_22_10_2.down (bind c_22_10_3.down c_22_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_16_0 : PLift (cut 22 16 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_16_1 : PLift (rest 22 16 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_16 : Rows 22 16 17 := single (bind c_22_16_0.down c_22_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_24_0 : PLift (cut 22 24 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_24_1 : PLift (rest 22 24 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_24 : Rows 22 24 25 := single (bind c_22_24_0.down c_22_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_25 : PLift (many 22 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_25 : Rows 22 25 26 := block c_22_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_49 : PLift (many 22 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_49 : Rows 22 49 50 := block c_22_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_19_0 : PLift (cut 23 19 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_19_1 : PLift (cut 23 19 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_19_2 : PLift (cut 23 19 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_19_3 : PLift (cut 23 19 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_19_4 : PLift (cut 23 19 15 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_19_5 : PLift (rest 23 19 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_19 : Rows 23 19 20 := single (bind c_23_19_0.down (bind c_23_19_1.down (bind c_23_19_2.down (bind c_23_19_3.down (bind c_23_19_4.down c_23_19_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_26_0 : PLift (cut 23 26 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_26_1 : PLift (rest 23 26 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_26 : Rows 23 26 27 := single (bind c_23_26_0.down c_23_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_33_0 : PLift (cut 23 33 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_33_1 : PLift (cut 23 33 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_33_2 : PLift (rest 23 33 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_33 : Rows 23 33 34 := single (bind c_23_33_0.down (bind c_23_33_1.down c_23_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_35_0 : PLift (cut 23 35 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_35_1 : PLift (rest 23 35 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_35 : Rows 23 35 36 := single (bind c_23_35_0.down c_23_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_46_0 : PLift (cut 23 46 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_46_1 : PLift (cut 23 46 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_46_2 : PLift (rest 23 46 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_46 : Rows 23 46 47 := single (bind c_23_46_0.down (bind c_23_46_1.down c_23_46_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_65_0 : PLift (cut 23 65 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_65_1 : PLift (cut 23 65 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_65_2 : PLift (rest 23 65 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_65 : Rows 23 65 66 := single (bind c_23_65_0.down (bind c_23_65_1.down c_23_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_3_0 : PLift (cut 24 3 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_3_1 : PLift (rest 24 3 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_3 : Rows 24 3 4 := single (bind c_24_3_0.down c_24_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_37_0 : PLift (cut 24 37 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_37_1 : PLift (cut 24 37 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_37_2 : PLift (cut 24 37 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_37_3 : PLift (cut 24 37 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_37_4 : PLift (cut 24 37 19 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_37_5 : PLift (rest 24 37 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_37 : Rows 24 37 38 := single (bind c_24_37_0.down (bind c_24_37_1.down (bind c_24_37_2.down (bind c_24_37_3.down (bind c_24_37_4.down c_24_37_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_45 : PLift (many 24 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_45 : Rows 24 45 46 := block c_24_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_62_0 : PLift (cut 24 62 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_62_1 : PLift (rest 24 62 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_62 : Rows 24 62 63 := single (bind c_24_62_0.down c_24_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_76 : PLift (many 24 76 72 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_76 : Rows 24 76 148 := block c_24_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_24_0 : PLift (cut 25 24 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_24_1 : PLift (rest 25 24 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_24 : Rows 25 24 25 := single (bind c_25_24_0.down c_25_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_27_0 : PLift (cut 25 27 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_27_1 : PLift (cut 25 27 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_27_2 : PLift (cut 25 27 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_27_3 : PLift (cut 25 27 19 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_27_4 : PLift (rest 25 27 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_27 : Rows 25 27 28 := single (bind c_25_27_0.down (bind c_25_27_1.down (bind c_25_27_2.down (bind c_25_27_3.down c_25_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_30_0 : PLift (cut 25 30 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_30_1 : PLift (cut 25 30 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_30_2 : PLift (cut 25 30 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_30_3 : PLift (cut 25 30 17 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_30_4 : PLift (cut 25 30 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_30_5 : PLift (rest 25 30 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_30 : Rows 25 30 31 := single (bind c_25_30_0.down (bind c_25_30_1.down (bind c_25_30_2.down (bind c_25_30_3.down (bind c_25_30_4.down c_25_30_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_45_0 : PLift (cut 25 45 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_45_1 : PLift (rest 25 45 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_45 : Rows 25 45 46 := single (bind c_25_45_0.down c_25_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_72_0 : PLift (cut 25 72 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_72_1 : PLift (cut 25 72 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_72_2 : PLift (rest 25 72 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_72 : Rows 25 72 73 := single (bind c_25_72_0.down (bind c_25_72_1.down c_25_72_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_73_0 : PLift (cut 25 73 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_73_1 : PLift (cut 25 73 23 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_73_2 : PLift (rest 25 73 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_73 : Rows 25 73 74 := single (bind c_25_73_0.down (bind c_25_73_1.down c_25_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_88 : PLift (many 25 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_88 : Rows 25 88 89 := block c_25_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_93 : PLift (many 25 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_93 : Rows 25 93 94 := block c_25_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_12_0 : PLift (cut 26 12 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_12_1 : PLift (cut 26 12 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_12_2 : PLift (cut 26 12 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_12_3 : PLift (cut 26 12 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_12_4 : PLift (rest 26 12 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_12 : Rows 26 12 13 := single (bind c_26_12_0.down (bind c_26_12_1.down (bind c_26_12_2.down (bind c_26_12_3.down c_26_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_14 : PLift (many 26 14 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_14 : Rows 26 14 16 := block c_26_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_20_0 : PLift (cut 26 20 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_20_1 : PLift (cut 26 20 21 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_20_2 : PLift (rest 26 20 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_20 : Rows 26 20 21 := single (bind c_26_20_0.down (bind c_26_20_1.down c_26_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_22_0 : PLift (cut 26 22 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_22_1 : PLift (cut 26 22 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_22_2 : PLift (cut 26 22 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_22_3 : PLift (cut 26 22 30 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_22_4 : PLift (rest 26 22 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_22 : Rows 26 22 23 := single (bind c_26_22_0.down (bind c_26_22_1.down (bind c_26_22_2.down (bind c_26_22_3.down c_26_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_54_0 : PLift (cut 26 54 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_54_1 : PLift (cut 26 54 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_54_2 : PLift (cut 26 54 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_54_3 : PLift (cut 26 54 15 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_54_4 : PLift (rest 26 54 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_54 : Rows 26 54 55 := single (bind c_26_54_0.down (bind c_26_54_1.down (bind c_26_54_2.down (bind c_26_54_3.down c_26_54_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_57_0 : PLift (cut 26 57 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_57_1 : PLift (rest 26 57 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_57 : Rows 26 57 58 := single (bind c_26_57_0.down c_26_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_91_0 : PLift (cut 26 91 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_91_1 : PLift (rest 26 91 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_91 : Rows 26 91 92 := single (bind c_26_91_0.down c_26_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_1 : PLift (many 27 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_1 : Rows 27 1 2 := block c_27_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_4_0 : PLift (cut 27 4 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_4_1 : PLift (cut 27 4 10 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_4_2 : PLift (rest 27 4 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_4 : Rows 27 4 5 := single (bind c_27_4_0.down (bind c_27_4_1.down c_27_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_20_0 : PLift (cut 27 20 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_20_1 : PLift (cut 27 20 15 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_20_2 : PLift (rest 27 20 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_20 : Rows 27 20 21 := single (bind c_27_20_0.down (bind c_27_20_1.down c_27_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_26_0 : PLift (cut 27 26 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_26_1 : PLift (cut 27 26 14 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_26_2 : PLift (cut 27 26 31 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_26_3 : PLift (rest 27 26 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_26 : Rows 27 26 27 := single (bind c_27_26_0.down (bind c_27_26_1.down (bind c_27_26_2.down c_27_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_30_0 : PLift (cut 27 30 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_30_1 : PLift (cut 27 30 18 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_30_2 : PLift (cut 27 30 34 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_30_3 : PLift (rest 27 30 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_30 : Rows 27 30 31 := single (bind c_27_30_0.down (bind c_27_30_1.down (bind c_27_30_2.down c_27_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_38 : PLift (many 27 38 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_38 : Rows 27 38 40 := block c_27_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_44_0 : PLift (cut 27 44 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_44_1 : PLift (cut 27 44 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_44_2 : PLift (cut 27 44 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_44_3 : PLift (rest 27 44 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_44 : Rows 27 44 45 := single (bind c_27_44_0.down (bind c_27_44_1.down (bind c_27_44_2.down c_27_44_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_63_0 : PLift (cut 27 63 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_63_1 : PLift (cut 27 63 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_63_2 : PLift (cut 27 63 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_63_3 : PLift (rest 27 63 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_63 : Rows 27 63 64 := single (bind c_27_63_0.down (bind c_27_63_1.down (bind c_27_63_2.down c_27_63_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_0_0 : PLift (cut 28 0 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_0_1 : PLift (rest 28 0 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_0 : Rows 28 0 1 := single (bind c_28_0_0.down c_28_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_1 : PLift (many 28 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_1 : Rows 28 1 2 := block c_28_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_51_0 : PLift (cut 28 51 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_51_1 : PLift (rest 28 51 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_51 : Rows 28 51 52 := single (bind c_28_51_0.down c_28_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_92_0 : PLift (cut 28 92 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_92_1 : PLift (rest 28 92 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_92 : Rows 28 92 93 := single (bind c_28_92_0.down c_28_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_9_0 : PLift (cut 29 9 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_9_1 : PLift (rest 29 9 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_9 : Rows 29 9 10 := single (bind c_29_9_0.down c_29_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_39_0 : PLift (cut 29 39 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_39_1 : PLift (cut 29 39 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_39_2 : PLift (cut 29 39 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_39_3 : PLift (cut 29 39 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_39_4 : PLift (cut 29 39 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_39_5 : PLift (rest 29 39 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_39 : Rows 29 39 40 := single (bind c_29_39_0.down (bind c_29_39_1.down (bind c_29_39_2.down (bind c_29_39_3.down (bind c_29_39_4.down c_29_39_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_44_0 : PLift (cut 29 44 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_44_1 : PLift (rest 29 44 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_44 : Rows 29 44 45 := single (bind c_29_44_0.down c_29_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_65_0 : PLift (cut 29 65 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_65_1 : PLift (cut 29 65 17 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_65_2 : PLift (rest 29 65 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_65 : Rows 29 65 66 := single (bind c_29_65_0.down (bind c_29_65_1.down c_29_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_73_0 : PLift (cut 29 73 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_73_1 : PLift (cut 29 73 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_73_2 : PLift (rest 29 73 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_73 : Rows 29 73 74 := single (bind c_29_73_0.down (bind c_29_73_1.down c_29_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_98_0 : PLift (cut 29 98 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_98_1 : PLift (rest 29 98 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_98 : Rows 29 98 99 := single (bind c_29_98_0.down c_29_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_111_0 : PLift (cut 29 111 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_111_1 : PLift (rest 29 111 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_111 : Rows 29 111 112 := single (bind c_29_111_0.down c_29_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_112 : PLift (many 29 112 40 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_112 : Rows 29 112 152 := block c_29_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_8 : PLift (many 30 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_8 : Rows 30 8 9 := block c_30_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_26_0 : PLift (cut 30 26 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_26_1 : PLift (cut 30 26 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_26_2 : PLift (cut 30 26 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_26_3 : PLift (cut 30 26 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_26_4 : PLift (rest 30 26 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_26 : Rows 30 26 27 := single (bind c_30_26_0.down (bind c_30_26_1.down (bind c_30_26_2.down (bind c_30_26_3.down c_30_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_37_0 : PLift (cut 30 37 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_37_1 : PLift (cut 30 37 13 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_37_2 : PLift (cut 30 37 38 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_37_3 : PLift (rest 30 37 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_37 : Rows 30 37 38 := single (bind c_30_37_0.down (bind c_30_37_1.down (bind c_30_37_2.down c_30_37_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_52 : PLift (many 30 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_52 : Rows 30 52 53 := block c_30_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_0 : PLift (cut 30 63 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_1 : PLift (cut 30 63 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_2 : PLift (cut 30 63 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_3 : PLift (cut 30 63 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_4 : PLift (cut 30 63 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_5 : PLift (cut 30 63 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_6 : PLift (cut 30 63 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_7 : PLift (cut 30 63 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_63_8 : PLift (rest 30 63 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_63 : Rows 30 63 64 := single (bind c_30_63_0.down (bind c_30_63_1.down (bind c_30_63_2.down (bind c_30_63_3.down (bind c_30_63_4.down (bind c_30_63_5.down (bind c_30_63_6.down (bind c_30_63_7.down c_30_63_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_0 : PLift (cut 30 74 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_1 : PLift (cut 30 74 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_2 : PLift (cut 30 74 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_3 : PLift (cut 30 74 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_4 : PLift (cut 30 74 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_5 : PLift (cut 30 74 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_6 : PLift (cut 30 74 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_74_7 : PLift (rest 30 74 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_74 : Rows 30 74 75 := single (bind c_30_74_0.down (bind c_30_74_1.down (bind c_30_74_2.down (bind c_30_74_3.down (bind c_30_74_4.down (bind c_30_74_5.down (bind c_30_74_6.down c_30_74_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_90_0 : PLift (cut 30 90 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_90_1 : PLift (rest 30 90 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_90 : Rows 30 90 91 := single (bind c_30_90_0.down c_30_90_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_101 : PLift (many 30 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_101 : Rows 30 101 102 := block c_30_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_1_0 : PLift (cut 31 1 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_1_1 : PLift (cut 31 1 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_1_2 : PLift (cut 31 1 24 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_1_3 : PLift (rest 31 1 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_1 : Rows 31 1 2 := single (bind c_31_1_0.down (bind c_31_1_1.down (bind c_31_1_2.down c_31_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_7 : PLift (many 31 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_7 : Rows 31 7 8 := block c_31_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_0 : PLift (cut 31 13 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_1 : PLift (cut 31 13 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_2 : PLift (cut 31 13 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_3 : PLift (cut 31 13 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_4 : PLift (cut 31 13 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_5 : PLift (cut 31 13 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_6 : PLift (cut 31 13 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_13_7 : PLift (rest 31 13 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_13 : Rows 31 13 14 := single (bind c_31_13_0.down (bind c_31_13_1.down (bind c_31_13_2.down (bind c_31_13_3.down (bind c_31_13_4.down (bind c_31_13_5.down (bind c_31_13_6.down c_31_13_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_26_0 : PLift (cut 31 26 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_26_1 : PLift (cut 31 26 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_26_2 : PLift (cut 31 26 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_26_3 : PLift (cut 31 26 28 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_26_4 : PLift (rest 31 26 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_26 : Rows 31 26 27 := single (bind c_31_26_0.down (bind c_31_26_1.down (bind c_31_26_2.down (bind c_31_26_3.down c_31_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_49_0 : PLift (cut 31 49 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_49_1 : PLift (rest 31 49 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_49 : Rows 31 49 50 := single (bind c_31_49_0.down c_31_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_57_0 : PLift (cut 31 57 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_57_1 : PLift (cut 31 57 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_57_2 : PLift (cut 31 57 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_57_3 : PLift (cut 31 57 16 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_57_4 : PLift (rest 31 57 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_57 : Rows 31 57 58 := single (bind c_31_57_0.down (bind c_31_57_1.down (bind c_31_57_2.down (bind c_31_57_3.down c_31_57_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_59_0 : PLift (cut 31 59 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_59_1 : PLift (cut 31 59 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_59_2 : PLift (cut 31 59 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_59_3 : PLift (cut 31 59 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_59_4 : PLift (cut 31 59 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_59_5 : PLift (cut 31 59 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_59_6 : PLift (rest 31 59 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_59 : Rows 31 59 60 := single (bind c_31_59_0.down (bind c_31_59_1.down (bind c_31_59_2.down (bind c_31_59_3.down (bind c_31_59_4.down (bind c_31_59_5.down c_31_59_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_0 : PLift (cut 31 67 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_1 : PLift (cut 31 67 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_2 : PLift (cut 31 67 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_3 : PLift (cut 31 67 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_4 : PLift (cut 31 67 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_5 : PLift (cut 31 67 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_6 : PLift (cut 31 67 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_7 : PLift (cut 31 67 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_8 : PLift (cut 31 67 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_67_9 : PLift (rest 31 67 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_67 : Rows 31 67 68 := single (bind c_31_67_0.down (bind c_31_67_1.down (bind c_31_67_2.down (bind c_31_67_3.down (bind c_31_67_4.down (bind c_31_67_5.down (bind c_31_67_6.down (bind c_31_67_7.down (bind c_31_67_8.down c_31_67_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_111 : PLift (many 31 111 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_111 : Rows 31 111 112 := block c_31_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_22_0 : PLift (cut 32 22 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_22_1 : PLift (cut 32 22 22 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_22_2 : PLift (rest 32 22 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_22 : Rows 32 22 23 := single (bind c_32_22_0.down (bind c_32_22_1.down c_32_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_29_0 : PLift (cut 32 29 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_29_1 : PLift (rest 32 29 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_29 : Rows 32 29 30 := single (bind c_32_29_0.down c_32_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_52 : PLift (many 32 52 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_52 : Rows 32 52 54 := block c_32_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_80 : PLift (many 32 80 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_80 : Rows 32 80 81 := block c_32_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_88 : PLift (many 32 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_88 : Rows 32 88 90 := block c_32_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_0_0 : PLift (cut 33 0 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_0_1 : PLift (rest 33 0 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_0 : Rows 33 0 1 := single (bind c_33_0_0.down c_33_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_5_0 : PLift (cut 33 5 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_5_1 : PLift (cut 33 5 24 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_5_2 : PLift (rest 33 5 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_5 : Rows 33 5 6 := single (bind c_33_5_0.down (bind c_33_5_1.down c_33_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_8 : PLift (many 33 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_8 : Rows 33 8 9 := block c_33_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_13_0 : PLift (cut 33 13 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_13_1 : PLift (cut 33 13 15 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_13_2 : PLift (rest 33 13 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_13 : Rows 33 13 14 := single (bind c_33_13_0.down (bind c_33_13_1.down c_33_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_32_0 : PLift (cut 33 32 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_32_1 : PLift (cut 33 32 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_32_2 : PLift (cut 33 32 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_32_3 : PLift (cut 33 32 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_32_4 : PLift (cut 33 32 26 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_32_5 : PLift (rest 33 32 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_32 : Rows 33 32 33 := single (bind c_33_32_0.down (bind c_33_32_1.down (bind c_33_32_2.down (bind c_33_32_3.down (bind c_33_32_4.down c_33_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_34_0 : PLift (cut 33 34 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_34_1 : PLift (cut 33 34 27 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_34_2 : PLift (rest 33 34 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_34 : Rows 33 34 35 := single (bind c_33_34_0.down (bind c_33_34_1.down c_33_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_35_0 : PLift (cut 33 35 0 45 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_35_1 : PLift (rest 33 35 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_35 : Rows 33 35 36 := single (bind c_33_35_0.down c_33_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_61 : PLift (many 33 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_61 : Rows 33 61 62 := block c_33_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_68_0 : PLift (cut 33 68 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_68_1 : PLift (cut 33 68 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_68_2 : PLift (cut 33 68 14 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_68_3 : PLift (rest 33 68 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_68 : Rows 33 68 69 := single (bind c_33_68_0.down (bind c_33_68_1.down (bind c_33_68_2.down c_33_68_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_96 : PLift (many 33 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_96 : Rows 33 96 98 := block c_33_96.down

end KThree.SupportBatch3
