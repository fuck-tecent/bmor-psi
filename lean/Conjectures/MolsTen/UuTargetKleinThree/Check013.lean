import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_1_0 : PLift (cut 20 1 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_1_1 : PLift (cut 20 1 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_1_2 : PLift (cut 20 1 11 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_1_3 : PLift (rest 20 1 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_1 : Rows 20 1 2 := single (bind c_20_1_0.down (bind c_20_1_1.down (bind c_20_1_2.down c_20_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_13_0 : PLift (cut 20 13 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_13_1 : PLift (rest 20 13 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_13 : Rows 20 13 14 := single (bind c_20_13_0.down c_20_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_22_0 : PLift (cut 20 22 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_22_1 : PLift (cut 20 22 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_22_2 : PLift (rest 20 22 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_22 : Rows 20 22 23 := single (bind c_20_22_0.down (bind c_20_22_1.down c_20_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_26 : PLift (many 20 26 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_26 : Rows 20 26 27 := block c_20_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_28_0 : PLift (cut 20 28 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_28_1 : PLift (cut 20 28 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_28_2 : PLift (rest 20 28 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_28 : Rows 20 28 29 := single (bind c_20_28_0.down (bind c_20_28_1.down c_20_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_37 : PLift (many 20 37 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_37 : Rows 20 37 39 := block c_20_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_40_0 : PLift (cut 20 40 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_40_1 : PLift (cut 20 40 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_40_2 : PLift (rest 20 40 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_40 : Rows 20 40 41 := single (bind c_20_40_0.down (bind c_20_40_1.down c_20_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_62 : PLift (many 20 62 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_62 : Rows 20 62 66 := block c_20_62.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_5_0 : PLift (cut 21 5 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_5_1 : PLift (cut 21 5 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_5_2 : PLift (cut 21 5 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_5_3 : PLift (cut 21 5 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_5_4 : PLift (cut 21 5 35 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_5_5 : PLift (rest 21 5 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_5 : Rows 21 5 6 := single (bind c_21_5_0.down (bind c_21_5_1.down (bind c_21_5_2.down (bind c_21_5_3.down (bind c_21_5_4.down c_21_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_12_0 : PLift (cut 21 12 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_12_1 : PLift (rest 21 12 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_12 : Rows 21 12 13 := single (bind c_21_12_0.down c_21_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_13_0 : PLift (cut 21 13 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_13_1 : PLift (cut 21 13 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_13_2 : PLift (rest 21 13 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_13 : Rows 21 13 14 := single (bind c_21_13_0.down (bind c_21_13_1.down c_21_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_35_0 : PLift (cut 21 35 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_35_1 : PLift (cut 21 35 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_35_2 : PLift (cut 21 35 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_35_3 : PLift (rest 21 35 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_35 : Rows 21 35 36 := single (bind c_21_35_0.down (bind c_21_35_1.down (bind c_21_35_2.down c_21_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_40 : PLift (many 21 40 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_40 : Rows 21 40 44 := block c_21_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_46_0 : PLift (cut 21 46 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_46_1 : PLift (rest 21 46 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_46 : Rows 21 46 47 := single (bind c_21_46_0.down c_21_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_55 : PLift (many 21 55 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_55 : Rows 21 55 59 := block c_21_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_61 : PLift (many 21 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_61 : Rows 21 61 62 := block c_21_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_26_0 : PLift (cut 22 26 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_26_1 : PLift (cut 22 26 21 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_26_2 : PLift (cut 22 26 33 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_26_3 : PLift (rest 22 26 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_26 : Rows 22 26 27 := single (bind c_22_26_0.down (bind c_22_26_1.down (bind c_22_26_2.down c_22_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_29_0 : PLift (cut 22 29 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_29_1 : PLift (cut 22 29 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_29_2 : PLift (cut 22 29 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_29_3 : PLift (cut 22 29 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_29_4 : PLift (cut 22 29 21 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_29_5 : PLift (rest 22 29 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_29 : Rows 22 29 30 := single (bind c_22_29_0.down (bind c_22_29_1.down (bind c_22_29_2.down (bind c_22_29_3.down (bind c_22_29_4.down c_22_29_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_31 : PLift (many 22 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_31 : Rows 22 31 32 := block c_22_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_35_0 : PLift (cut 22 35 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_35_1 : PLift (cut 22 35 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_35_2 : PLift (rest 22 35 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_35 : Rows 22 35 36 := single (bind c_22_35_0.down (bind c_22_35_1.down c_22_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_39_0 : PLift (cut 22 39 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_39_1 : PLift (cut 22 39 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_39_2 : PLift (rest 22 39 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_39 : Rows 22 39 40 := single (bind c_22_39_0.down (bind c_22_39_1.down c_22_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_46 : PLift (many 22 46 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_46 : Rows 22 46 49 := block c_22_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_12_0 : PLift (cut 23 12 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_12_1 : PLift (rest 23 12 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_12 : Rows 23 12 13 := single (bind c_23_12_0.down c_23_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_13_0 : PLift (cut 23 13 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_13_1 : PLift (cut 23 13 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_13_2 : PLift (cut 23 13 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_13_3 : PLift (rest 23 13 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_13 : Rows 23 13 14 := single (bind c_23_13_0.down (bind c_23_13_1.down (bind c_23_13_2.down c_23_13_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_37_0 : PLift (cut 23 37 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_37_1 : PLift (rest 23 37 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_37 : Rows 23 37 38 := single (bind c_23_37_0.down c_23_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_59_0 : PLift (cut 23 59 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_59_1 : PLift (rest 23 59 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_59 : Rows 23 59 60 := single (bind c_23_59_0.down c_23_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_62_0 : PLift (cut 23 62 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_62_1 : PLift (rest 23 62 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_62 : Rows 23 62 63 := single (bind c_23_62_0.down c_23_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_78 : PLift (many 23 78 74 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_78 : Rows 23 78 152 := block c_23_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_15_0 : PLift (cut 24 15 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_15_1 : PLift (cut 24 15 14 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_15_2 : PLift (rest 24 15 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_15 : Rows 24 15 16 := single (bind c_24_15_0.down (bind c_24_15_1.down c_24_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_33 : PLift (many 24 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_33 : Rows 24 33 34 := block c_24_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_1_0 : PLift (cut 25 1 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_1_1 : PLift (cut 25 1 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_1_2 : PLift (cut 25 1 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_1_3 : PLift (cut 25 1 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_1_4 : PLift (rest 25 1 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_1 : Rows 25 1 2 := single (bind c_25_1_0.down (bind c_25_1_1.down (bind c_25_1_2.down (bind c_25_1_3.down c_25_1_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_54_0 : PLift (cut 25 54 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_54_1 : PLift (cut 25 54 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_54_2 : PLift (rest 25 54 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_54 : Rows 25 54 55 := single (bind c_25_54_0.down (bind c_25_54_1.down c_25_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_64_0 : PLift (cut 25 64 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_64_1 : PLift (rest 25 64 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_64 : Rows 25 64 65 := single (bind c_25_64_0.down c_25_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_71_0 : PLift (cut 25 71 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_71_1 : PLift (rest 25 71 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_71 : Rows 25 71 72 := single (bind c_25_71_0.down c_25_71_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_94 : PLift (many 25 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_94 : Rows 25 94 95 := block c_25_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_101 : PLift (many 25 101 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_101 : Rows 25 101 105 := block c_25_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_108 : PLift (many 25 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_108 : Rows 25 108 109 := block c_25_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_109 : PLift (many 25 109 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_109 : Rows 25 109 144 := block c_25_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_16_0 : PLift (cut 26 16 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_16_1 : PLift (rest 26 16 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_16 : Rows 26 16 17 := single (bind c_26_16_0.down c_26_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_21_0 : PLift (cut 26 21 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_21_1 : PLift (cut 26 21 33 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_21_2 : PLift (rest 26 21 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_21 : Rows 26 21 22 := single (bind c_26_21_0.down (bind c_26_21_1.down c_26_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_33_0 : PLift (cut 26 33 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_33_1 : PLift (cut 26 33 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_33_2 : PLift (cut 26 33 28 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_33_3 : PLift (rest 26 33 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_33 : Rows 26 33 34 := single (bind c_26_33_0.down (bind c_26_33_1.down (bind c_26_33_2.down c_26_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_35_0 : PLift (cut 26 35 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_35_1 : PLift (cut 26 35 16 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_35_2 : PLift (cut 26 35 30 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_35_3 : PLift (rest 26 35 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_35 : Rows 26 35 36 := single (bind c_26_35_0.down (bind c_26_35_1.down (bind c_26_35_2.down c_26_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_51_0 : PLift (cut 26 51 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_51_1 : PLift (cut 26 51 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_51_2 : PLift (cut 26 51 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_51_3 : PLift (rest 26 51 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_51 : Rows 26 51 52 := single (bind c_26_51_0.down (bind c_26_51_1.down (bind c_26_51_2.down c_26_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_61_0 : PLift (cut 26 61 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_61_1 : PLift (rest 26 61 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_61 : Rows 26 61 62 := single (bind c_26_61_0.down c_26_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_73 : PLift (many 26 73 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_73 : Rows 26 73 75 := block c_26_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_84_0 : PLift (cut 26 84 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_84_1 : PLift (rest 26 84 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_84 : Rows 26 84 85 := single (bind c_26_84_0.down c_26_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_16_0 : PLift (cut 27 16 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_16_1 : PLift (rest 27 16 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_16 : Rows 27 16 17 := single (bind c_27_16_0.down c_27_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_45_0 : PLift (cut 27 45 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_45_1 : PLift (cut 27 45 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_45_2 : PLift (cut 27 45 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_45_3 : PLift (rest 27 45 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_45 : Rows 27 45 46 := single (bind c_27_45_0.down (bind c_27_45_1.down (bind c_27_45_2.down c_27_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_50_0 : PLift (cut 27 50 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_50_1 : PLift (rest 27 50 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_50 : Rows 27 50 51 := single (bind c_27_50_0.down c_27_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_54_0 : PLift (cut 27 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_54_1 : PLift (cut 27 54 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_54_2 : PLift (cut 27 54 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_54_3 : PLift (rest 27 54 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_54 : Rows 27 54 55 := single (bind c_27_54_0.down (bind c_27_54_1.down (bind c_27_54_2.down c_27_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_56_0 : PLift (cut 27 56 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_56_1 : PLift (rest 27 56 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_56 : Rows 27 56 57 := single (bind c_27_56_0.down c_27_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_102 : PLift (many 27 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_102 : Rows 27 102 103 := block c_27_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_109 : PLift (many 27 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_109 : Rows 27 109 110 := block c_27_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_58_0 : PLift (cut 28 58 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_58_1 : PLift (cut 28 58 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_58_2 : PLift (cut 28 58 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_58_3 : PLift (cut 28 58 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_58_4 : PLift (cut 28 58 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_58_5 : PLift (rest 28 58 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_58 : Rows 28 58 59 := single (bind c_28_58_0.down (bind c_28_58_1.down (bind c_28_58_2.down (bind c_28_58_3.down (bind c_28_58_4.down c_28_58_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_59_0 : PLift (cut 28 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_59_1 : PLift (cut 28 59 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_59_2 : PLift (cut 28 59 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_59_3 : PLift (cut 28 59 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_59_4 : PLift (cut 28 59 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_59_5 : PLift (cut 28 59 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_59_6 : PLift (rest 28 59 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_59 : Rows 28 59 60 := single (bind c_28_59_0.down (bind c_28_59_1.down (bind c_28_59_2.down (bind c_28_59_3.down (bind c_28_59_4.down (bind c_28_59_5.down c_28_59_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_61_0 : PLift (cut 28 61 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_61_1 : PLift (cut 28 61 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_61_2 : PLift (rest 28 61 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_61 : Rows 28 61 62 := single (bind c_28_61_0.down (bind c_28_61_1.down c_28_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_72_0 : PLift (cut 28 72 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_72_1 : PLift (cut 28 72 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_72_2 : PLift (cut 28 72 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_72_3 : PLift (cut 28 72 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_72_4 : PLift (cut 28 72 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_72_5 : PLift (cut 28 72 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_72_6 : PLift (rest 28 72 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_72 : Rows 28 72 73 := single (bind c_28_72_0.down (bind c_28_72_1.down (bind c_28_72_2.down (bind c_28_72_3.down (bind c_28_72_4.down (bind c_28_72_5.down c_28_72_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_105 : PLift (many 28 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_105 : Rows 28 105 106 := block c_28_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_110_0 : PLift (cut 28 110 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_110_1 : PLift (rest 28 110 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_110 : Rows 28 110 111 := single (bind c_28_110_0.down c_28_110_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_4_0 : PLift (cut 29 4 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_4_1 : PLift (rest 29 4 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_4 : Rows 29 4 5 := single (bind c_29_4_0.down c_29_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_10_0 : PLift (cut 29 10 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_10_1 : PLift (rest 29 10 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_10 : Rows 29 10 11 := single (bind c_29_10_0.down c_29_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_14_0 : PLift (cut 29 14 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_14_1 : PLift (rest 29 14 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_14 : Rows 29 14 15 := single (bind c_29_14_0.down c_29_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_26_0 : PLift (cut 29 26 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_26_1 : PLift (cut 29 26 21 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_26_2 : PLift (cut 29 26 40 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_26_3 : PLift (rest 29 26 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_26 : Rows 29 26 27 := single (bind c_29_26_0.down (bind c_29_26_1.down (bind c_29_26_2.down c_29_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_32_0 : PLift (cut 29 32 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_32_1 : PLift (cut 29 32 14 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_32_2 : PLift (rest 29 32 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_32 : Rows 29 32 33 := single (bind c_29_32_0.down (bind c_29_32_1.down c_29_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_46 : PLift (many 29 46 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_46 : Rows 29 46 48 := block c_29_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_55 : PLift (many 29 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_55 : Rows 29 55 56 := block c_29_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_74_0 : PLift (cut 29 74 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_74_1 : PLift (cut 29 74 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_74_2 : PLift (cut 29 74 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_74_3 : PLift (cut 29 74 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_74_4 : PLift (cut 29 74 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_74_5 : PLift (rest 29 74 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_74 : Rows 29 74 75 := single (bind c_29_74_0.down (bind c_29_74_1.down (bind c_29_74_2.down (bind c_29_74_3.down (bind c_29_74_4.down c_29_74_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_1_0 : PLift (cut 30 1 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_1_1 : PLift (cut 30 1 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_1_2 : PLift (cut 30 1 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_1_3 : PLift (cut 30 1 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_1_4 : PLift (cut 30 1 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_1_5 : PLift (cut 30 1 30 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_1_6 : PLift (rest 30 1 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_1 : Rows 30 1 2 := single (bind c_30_1_0.down (bind c_30_1_1.down (bind c_30_1_2.down (bind c_30_1_3.down (bind c_30_1_4.down (bind c_30_1_5.down c_30_1_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_0 : PLift (cut 30 16 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_1 : PLift (cut 30 16 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_2 : PLift (cut 30 16 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_3 : PLift (cut 30 16 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_4 : PLift (cut 30 16 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_5 : PLift (cut 30 16 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_6 : PLift (cut 30 16 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_7 : PLift (cut 30 16 32 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_8 : PLift (cut 30 16 41 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_16_9 : PLift (rest 30 16 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_16 : Rows 30 16 17 := single (bind c_30_16_0.down (bind c_30_16_1.down (bind c_30_16_2.down (bind c_30_16_3.down (bind c_30_16_4.down (bind c_30_16_5.down (bind c_30_16_6.down (bind c_30_16_7.down (bind c_30_16_8.down c_30_16_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_39 : PLift (many 30 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_39 : Rows 30 39 40 := block c_30_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_41_0 : PLift (cut 30 41 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_41_1 : PLift (cut 30 41 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_41_2 : PLift (cut 30 41 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_41_3 : PLift (rest 30 41 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_41 : Rows 30 41 42 := single (bind c_30_41_0.down (bind c_30_41_1.down (bind c_30_41_2.down c_30_41_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_42_0 : PLift (cut 30 42 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_42_1 : PLift (cut 30 42 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_42_2 : PLift (cut 30 42 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_42_3 : PLift (cut 30 42 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_42_4 : PLift (cut 30 42 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_42_5 : PLift (cut 30 42 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_42_6 : PLift (rest 30 42 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_42 : Rows 30 42 43 := single (bind c_30_42_0.down (bind c_30_42_1.down (bind c_30_42_2.down (bind c_30_42_3.down (bind c_30_42_4.down (bind c_30_42_5.down c_30_42_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_84_0 : PLift (cut 30 84 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_84_1 : PLift (cut 30 84 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_84_2 : PLift (rest 30 84 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_84 : Rows 30 84 85 := single (bind c_30_84_0.down (bind c_30_84_1.down c_30_84_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_104_0 : PLift (cut 30 104 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_104_1 : PLift (cut 30 104 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_104_2 : PLift (rest 30 104 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_104 : Rows 30 104 105 := single (bind c_30_104_0.down (bind c_30_104_1.down c_30_104_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_108_0 : PLift (cut 30 108 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_108_1 : PLift (rest 30 108 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_108 : Rows 30 108 109 := single (bind c_30_108_0.down c_30_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_0 : PLift (cut 31 9 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_1 : PLift (cut 31 9 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_2 : PLift (cut 31 9 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_3 : PLift (cut 31 9 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_4 : PLift (cut 31 9 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_5 : PLift (cut 31 9 28 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_6 : PLift (cut 31 9 34 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_9_7 : PLift (rest 31 9 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_9 : Rows 31 9 10 := single (bind c_31_9_0.down (bind c_31_9_1.down (bind c_31_9_2.down (bind c_31_9_3.down (bind c_31_9_4.down (bind c_31_9_5.down (bind c_31_9_6.down c_31_9_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_15_0 : PLift (cut 31 15 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_15_1 : PLift (cut 31 15 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_15_2 : PLift (cut 31 15 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_15_3 : PLift (cut 31 15 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_15_4 : PLift (cut 31 15 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_15_5 : PLift (cut 31 15 32 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_15_6 : PLift (rest 31 15 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_15 : Rows 31 15 16 := single (bind c_31_15_0.down (bind c_31_15_1.down (bind c_31_15_2.down (bind c_31_15_3.down (bind c_31_15_4.down (bind c_31_15_5.down c_31_15_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_24_0 : PLift (cut 31 24 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_24_1 : PLift (cut 31 24 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_24_2 : PLift (cut 31 24 20 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_24_3 : PLift (cut 31 24 32 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_24_4 : PLift (rest 31 24 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_24 : Rows 31 24 25 := single (bind c_31_24_0.down (bind c_31_24_1.down (bind c_31_24_2.down (bind c_31_24_3.down c_31_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_32 : PLift (many 31 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_32 : Rows 31 32 33 := block c_31_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_36_0 : PLift (cut 31 36 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_36_1 : PLift (cut 31 36 10 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_36_2 : PLift (rest 31 36 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_36 : Rows 31 36 37 := single (bind c_31_36_0.down (bind c_31_36_1.down c_31_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_47 : PLift (many 31 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_47 : Rows 31 47 48 := block c_31_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_52 : PLift (many 31 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_52 : Rows 31 52 53 := block c_31_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_56_0 : PLift (cut 31 56 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_56_1 : PLift (cut 31 56 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_56_2 : PLift (cut 31 56 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_56_3 : PLift (cut 31 56 19 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_56_4 : PLift (rest 31 56 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_56 : Rows 31 56 57 := single (bind c_31_56_0.down (bind c_31_56_1.down (bind c_31_56_2.down (bind c_31_56_3.down c_31_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_0 : PLift (cut 31 71 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_1 : PLift (cut 31 71 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_2 : PLift (cut 31 71 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_3 : PLift (cut 31 71 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_4 : PLift (cut 31 71 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_5 : PLift (cut 31 71 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_6 : PLift (cut 31 71 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_7 : PLift (cut 31 71 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_8 : PLift (cut 31 71 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_9 : PLift (cut 31 71 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_10 : PLift (cut 31 71 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_11 : PLift (cut 31 71 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_71_12 : PLift (rest 31 71 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_71 : Rows 31 71 72 := single (bind c_31_71_0.down (bind c_31_71_1.down (bind c_31_71_2.down (bind c_31_71_3.down (bind c_31_71_4.down (bind c_31_71_5.down (bind c_31_71_6.down (bind c_31_71_7.down (bind c_31_71_8.down (bind c_31_71_9.down (bind c_31_71_10.down (bind c_31_71_11.down c_31_71_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_101_0 : PLift (cut 31 101 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_101_1 : PLift (rest 31 101 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_101 : Rows 31 101 102 := single (bind c_31_101_0.down c_31_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_103 : PLift (many 31 103 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_103 : Rows 31 103 104 := block c_31_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_38_0 : PLift (cut 32 38 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_38_1 : PLift (cut 32 38 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_38_2 : PLift (cut 32 38 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_38_3 : PLift (cut 32 38 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_38_4 : PLift (rest 32 38 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_38 : Rows 32 38 39 := single (bind c_32_38_0.down (bind c_32_38_1.down (bind c_32_38_2.down (bind c_32_38_3.down c_32_38_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_76 : PLift (many 32 76 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_76 : Rows 32 76 77 := block c_32_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_109 : PLift (many 32 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_109 : Rows 32 109 110 := block c_32_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_110 : PLift (many 32 110 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_110 : Rows 32 110 111 := block c_32_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_19_0 : PLift (cut 33 19 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_19_1 : PLift (rest 33 19 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_19 : Rows 33 19 20 := single (bind c_33_19_0.down c_33_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_41_0 : PLift (cut 33 41 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_41_1 : PLift (cut 33 41 20 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_41_2 : PLift (rest 33 41 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_41 : Rows 33 41 42 := single (bind c_33_41_0.down (bind c_33_41_1.down c_33_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_56_0 : PLift (cut 33 56 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_56_1 : PLift (rest 33 56 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_56 : Rows 33 56 57 := single (bind c_33_56_0.down c_33_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_60_0 : PLift (cut 33 60 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_60_1 : PLift (rest 33 60 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_60 : Rows 33 60 61 := single (bind c_33_60_0.down c_33_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_74_0 : PLift (cut 33 74 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_74_1 : PLift (cut 33 74 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_74_2 : PLift (cut 33 74 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_74_3 : PLift (rest 33 74 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_74 : Rows 33 74 75 := single (bind c_33_74_0.down (bind c_33_74_1.down (bind c_33_74_2.down c_33_74_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_80 : PLift (many 33 80 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_80 : Rows 33 80 85 := block c_33_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_108 : PLift (many 33 108 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_108 : Rows 33 108 110 := block c_33_108.down

end KThree.SupportBatch3
