import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_5_0 : PLift (cut 20 5 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_5_1 : PLift (cut 20 5 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_5_2 : PLift (cut 20 5 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_5_3 : PLift (rest 20 5 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_5 : Rows 20 5 6 := single (bind c_20_5_0.down (bind c_20_5_1.down (bind c_20_5_2.down c_20_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_11 : PLift (many 20 11 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_11 : Rows 20 11 13 := block c_20_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_14 : PLift (many 20 14 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_14 : Rows 20 14 16 := block c_20_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_45_0 : PLift (cut 20 45 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_45_1 : PLift (rest 20 45 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_45 : Rows 20 45 46 := single (bind c_20_45_0.down c_20_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_55_0 : PLift (cut 20 55 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_55_1 : PLift (rest 20 55 1 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_55 : Rows 20 55 56 := single (bind c_20_55_0.down c_20_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_67 : PLift (many 20 67 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_67 : Rows 20 67 72 := block c_20_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_77 : PLift (many 20 77 13 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_77 : Rows 20 77 90 := block c_20_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_11_0 : PLift (cut 21 11 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_11_1 : PLift (rest 21 11 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_11 : Rows 21 11 12 := single (bind c_21_11_0.down c_21_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_17_0 : PLift (cut 21 17 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_17_1 : PLift (cut 21 17 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_17_2 : PLift (cut 21 17 8 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_17_3 : PLift (cut 21 17 21 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_17_4 : PLift (rest 21 17 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_17 : Rows 21 17 18 := single (bind c_21_17_0.down (bind c_21_17_1.down (bind c_21_17_2.down (bind c_21_17_3.down c_21_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_22 : PLift (many 21 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_22 : Rows 21 22 23 := block c_21_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_28_0 : PLift (cut 21 28 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_28_1 : PLift (rest 21 28 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_28 : Rows 21 28 29 := single (bind c_21_28_0.down c_21_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_73_0 : PLift (cut 21 73 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_73_1 : PLift (cut 21 73 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_73_2 : PLift (rest 21 73 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_73 : Rows 21 73 74 := single (bind c_21_73_0.down (bind c_21_73_1.down c_21_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_3_0 : PLift (cut 22 3 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_3_1 : PLift (rest 22 3 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_3 : Rows 22 3 4 := single (bind c_22_3_0.down c_22_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_13_0 : PLift (cut 22 13 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_13_1 : PLift (rest 22 13 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_13 : Rows 22 13 14 := single (bind c_22_13_0.down c_22_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_18_0 : PLift (cut 22 18 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_18_1 : PLift (cut 22 18 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_18_2 : PLift (cut 22 18 18 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_18_3 : PLift (rest 22 18 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_18 : Rows 22 18 19 := single (bind c_22_18_0.down (bind c_22_18_1.down (bind c_22_18_2.down c_22_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_36_0 : PLift (cut 22 36 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_36_1 : PLift (cut 22 36 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_36_2 : PLift (rest 22 36 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_36 : Rows 22 36 37 := single (bind c_22_36_0.down (bind c_22_36_1.down c_22_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_64 : PLift (many 22 64 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_64 : Rows 22 64 69 := block c_22_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_73 : PLift (many 22 73 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_73 : Rows 22 73 75 := block c_22_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_3 : PLift (many 23 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_3 : Rows 23 3 4 := block c_23_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_40 : PLift (many 23 40 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_40 : Rows 23 40 43 := block c_23_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_12_0 : PLift (cut 24 12 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_12_1 : PLift (rest 24 12 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_12 : Rows 24 12 13 := single (bind c_24_12_0.down c_24_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_24 : PLift (many 24 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_24 : Rows 24 24 25 := block c_24_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_38_0 : PLift (cut 24 38 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_38_1 : PLift (cut 24 38 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_38_2 : PLift (cut 24 38 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_38_3 : PLift (cut 24 38 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_38_4 : PLift (cut 24 38 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_38_5 : PLift (cut 24 38 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_38_6 : PLift (rest 24 38 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_38 : Rows 24 38 39 := single (bind c_24_38_0.down (bind c_24_38_1.down (bind c_24_38_2.down (bind c_24_38_3.down (bind c_24_38_4.down (bind c_24_38_5.down c_24_38_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_52 : PLift (many 24 52 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_52 : Rows 24 52 56 := block c_24_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_5_0 : PLift (cut 25 5 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_5_1 : PLift (cut 25 5 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_5_2 : PLift (cut 25 5 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_5_3 : PLift (cut 25 5 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_5_4 : PLift (rest 25 5 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_5 : Rows 25 5 6 := single (bind c_25_5_0.down (bind c_25_5_1.down (bind c_25_5_2.down (bind c_25_5_3.down c_25_5_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_23_0 : PLift (cut 25 23 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_23_1 : PLift (cut 25 23 29 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_23_2 : PLift (rest 25 23 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_23 : Rows 25 23 24 := single (bind c_25_23_0.down (bind c_25_23_1.down c_25_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_34_0 : PLift (cut 25 34 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_34_1 : PLift (cut 25 34 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_34_2 : PLift (cut 25 34 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_34_3 : PLift (cut 25 34 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_34_4 : PLift (rest 25 34 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_34 : Rows 25 34 35 := single (bind c_25_34_0.down (bind c_25_34_1.down (bind c_25_34_2.down (bind c_25_34_3.down c_25_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_37_0 : PLift (cut 25 37 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_37_1 : PLift (cut 25 37 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_37_2 : PLift (cut 25 37 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_37_3 : PLift (cut 25 37 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_37_4 : PLift (cut 25 37 22 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_37_5 : PLift (rest 25 37 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_37 : Rows 25 37 38 := single (bind c_25_37_0.down (bind c_25_37_1.down (bind c_25_37_2.down (bind c_25_37_3.down (bind c_25_37_4.down c_25_37_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_39_0 : PLift (cut 25 39 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_39_1 : PLift (cut 25 39 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_39_2 : PLift (cut 25 39 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_39_3 : PLift (cut 25 39 23 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_39_4 : PLift (cut 25 39 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_39_5 : PLift (rest 25 39 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_39 : Rows 25 39 40 := single (bind c_25_39_0.down (bind c_25_39_1.down (bind c_25_39_2.down (bind c_25_39_3.down (bind c_25_39_4.down c_25_39_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_52_0 : PLift (cut 25 52 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_52_1 : PLift (rest 25 52 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_52 : Rows 25 52 53 := single (bind c_25_52_0.down c_25_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_61_0 : PLift (cut 25 61 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_61_1 : PLift (rest 25 61 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_61 : Rows 25 61 62 := single (bind c_25_61_0.down c_25_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_66_0 : PLift (cut 25 66 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_66_1 : PLift (cut 25 66 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_66_2 : PLift (cut 25 66 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_66_3 : PLift (rest 25 66 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_66 : Rows 25 66 67 := single (bind c_25_66_0.down (bind c_25_66_1.down (bind c_25_66_2.down c_25_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_69_0 : PLift (cut 25 69 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_69_1 : PLift (cut 25 69 2 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_69_2 : PLift (cut 25 69 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_69_3 : PLift (cut 25 69 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_69_4 : PLift (cut 25 69 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_69_5 : PLift (rest 25 69 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_69 : Rows 25 69 70 := single (bind c_25_69_0.down (bind c_25_69_1.down (bind c_25_69_2.down (bind c_25_69_3.down (bind c_25_69_4.down c_25_69_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_74_0 : PLift (cut 25 74 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_74_1 : PLift (cut 25 74 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_74_2 : PLift (cut 25 74 7 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_74_3 : PLift (cut 25 74 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_74_4 : PLift (rest 25 74 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_74 : Rows 25 74 75 := single (bind c_25_74_0.down (bind c_25_74_1.down (bind c_25_74_2.down (bind c_25_74_3.down c_25_74_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_2_0 : PLift (cut 26 2 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_2_1 : PLift (rest 26 2 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_2 : Rows 26 2 3 := single (bind c_26_2_0.down c_26_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_23 : PLift (many 26 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_23 : Rows 26 23 24 := block c_26_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_47_0 : PLift (cut 26 47 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_47_1 : PLift (rest 26 47 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_47 : Rows 26 47 48 := single (bind c_26_47_0.down c_26_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_99 : PLift (many 26 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_99 : Rows 26 99 100 := block c_26_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_2_0 : PLift (cut 27 2 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_2_1 : PLift (rest 27 2 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_2 : Rows 27 2 3 := single (bind c_27_2_0.down c_27_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_17_0 : PLift (cut 27 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_17_1 : PLift (cut 27 17 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_17_2 : PLift (cut 27 17 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_17_3 : PLift (cut 27 17 19 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_17_4 : PLift (cut 27 17 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_17_5 : PLift (cut 27 17 34 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_17_6 : PLift (rest 27 17 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_17 : Rows 27 17 18 := single (bind c_27_17_0.down (bind c_27_17_1.down (bind c_27_17_2.down (bind c_27_17_3.down (bind c_27_17_4.down (bind c_27_17_5.down c_27_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_36_0 : PLift (cut 27 36 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_36_1 : PLift (cut 27 36 22 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_36_2 : PLift (rest 27 36 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_36 : Rows 27 36 37 := single (bind c_27_36_0.down (bind c_27_36_1.down c_27_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_61_0 : PLift (cut 27 61 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_61_1 : PLift (cut 27 61 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_61_2 : PLift (cut 27 61 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_61_3 : PLift (rest 27 61 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_61 : Rows 27 61 62 := single (bind c_27_61_0.down (bind c_27_61_1.down (bind c_27_61_2.down c_27_61_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_70_0 : PLift (cut 27 70 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_70_1 : PLift (rest 27 70 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_70 : Rows 27 70 71 := single (bind c_27_70_0.down c_27_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_71_0 : PLift (cut 27 71 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_71_1 : PLift (rest 27 71 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_71 : Rows 27 71 72 := single (bind c_27_71_0.down c_27_71_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_88 : PLift (many 27 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_88 : Rows 27 88 90 := block c_27_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_2_0 : PLift (cut 28 2 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_2_1 : PLift (cut 28 2 8 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_2_2 : PLift (rest 28 2 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_2 : Rows 28 2 3 := single (bind c_28_2_0.down (bind c_28_2_1.down c_28_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_7_0 : PLift (cut 28 7 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_7_1 : PLift (rest 28 7 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_7 : Rows 28 7 8 := single (bind c_28_7_0.down c_28_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_18_0 : PLift (cut 28 18 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_18_1 : PLift (cut 28 18 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_18_2 : PLift (cut 28 18 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_18_3 : PLift (cut 28 18 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_18_4 : PLift (cut 28 18 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_18_5 : PLift (cut 28 18 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_18_6 : PLift (rest 28 18 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_18 : Rows 28 18 19 := single (bind c_28_18_0.down (bind c_28_18_1.down (bind c_28_18_2.down (bind c_28_18_3.down (bind c_28_18_4.down (bind c_28_18_5.down c_28_18_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_38_0 : PLift (cut 28 38 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_38_1 : PLift (cut 28 38 9 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_38_2 : PLift (cut 28 38 27 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_38_3 : PLift (rest 28 38 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_38 : Rows 28 38 39 := single (bind c_28_38_0.down (bind c_28_38_1.down (bind c_28_38_2.down c_28_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_43 : PLift (many 28 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_43 : Rows 28 43 44 := block c_28_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_46_0 : PLift (cut 28 46 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_46_1 : PLift (cut 28 46 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_46_2 : PLift (cut 28 46 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_46_3 : PLift (cut 28 46 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_46_4 : PLift (cut 28 46 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_46_5 : PLift (rest 28 46 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_46 : Rows 28 46 47 := single (bind c_28_46_0.down (bind c_28_46_1.down (bind c_28_46_2.down (bind c_28_46_3.down (bind c_28_46_4.down c_28_46_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_48 : PLift (many 28 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_48 : Rows 28 48 49 := block c_28_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_54_0 : PLift (cut 28 54 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_54_1 : PLift (cut 28 54 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_54_2 : PLift (rest 28 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_54 : Rows 28 54 55 := single (bind c_28_54_0.down (bind c_28_54_1.down c_28_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_60_0 : PLift (cut 28 60 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_60_1 : PLift (cut 28 60 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_60_2 : PLift (rest 28 60 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_60 : Rows 28 60 61 := single (bind c_28_60_0.down (bind c_28_60_1.down c_28_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_79 : PLift (many 28 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_79 : Rows 28 79 81 := block c_28_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_83_0 : PLift (cut 28 83 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_83_1 : PLift (cut 28 83 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_83_2 : PLift (rest 28 83 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_83 : Rows 28 83 84 := single (bind c_28_83_0.down (bind c_28_83_1.down c_28_83_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_91_0 : PLift (cut 28 91 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_91_1 : PLift (rest 28 91 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_91 : Rows 28 91 92 := single (bind c_28_91_0.down c_28_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_99_0 : PLift (cut 28 99 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_99_1 : PLift (rest 28 99 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_99 : Rows 28 99 100 := single (bind c_28_99_0.down c_28_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_107 : PLift (many 28 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_107 : Rows 28 107 108 := block c_28_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_1_0 : PLift (cut 29 1 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_1_1 : PLift (rest 29 1 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_1 : Rows 29 1 2 := single (bind c_29_1_0.down c_29_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_20_0 : PLift (cut 29 20 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_20_1 : PLift (cut 29 20 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_20_2 : PLift (cut 29 20 26 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_20_3 : PLift (rest 29 20 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_20 : Rows 29 20 21 := single (bind c_29_20_0.down (bind c_29_20_1.down (bind c_29_20_2.down c_29_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_100_0 : PLift (cut 29 100 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_100_1 : PLift (rest 29 100 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_100 : Rows 29 100 101 := single (bind c_29_100_0.down c_29_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_105 : PLift (many 29 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_105 : Rows 29 105 106 := block c_29_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_108_0 : PLift (cut 29 108 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_108_1 : PLift (rest 29 108 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_108 : Rows 29 108 109 := single (bind c_29_108_0.down c_29_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_110 : PLift (many 29 110 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_110 : Rows 29 110 111 := block c_29_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_3_0 : PLift (cut 30 3 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_3_1 : PLift (cut 30 3 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_3_2 : PLift (cut 30 3 18 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_3_3 : PLift (rest 30 3 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_3 : Rows 30 3 4 := single (bind c_30_3_0.down (bind c_30_3_1.down (bind c_30_3_2.down c_30_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_0 : PLift (cut 30 13 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_1 : PLift (cut 30 13 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_2 : PLift (cut 30 13 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_3 : PLift (cut 30 13 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_4 : PLift (cut 30 13 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_5 : PLift (cut 30 13 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_6 : PLift (cut 30 13 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_7 : PLift (cut 30 13 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_8 : PLift (cut 30 13 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_9 : PLift (cut 30 13 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_10 : PLift (cut 30 13 36 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_13_11 : PLift (rest 30 13 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_13 : Rows 30 13 14 := single (bind c_30_13_0.down (bind c_30_13_1.down (bind c_30_13_2.down (bind c_30_13_3.down (bind c_30_13_4.down (bind c_30_13_5.down (bind c_30_13_6.down (bind c_30_13_7.down (bind c_30_13_8.down (bind c_30_13_9.down (bind c_30_13_10.down c_30_13_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_34_0 : PLift (cut 30 34 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_34_1 : PLift (cut 30 34 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_34_2 : PLift (cut 30 34 28 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_34_3 : PLift (cut 30 34 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_34_4 : PLift (cut 30 34 42 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_34_5 : PLift (rest 30 34 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_34 : Rows 30 34 35 := single (bind c_30_34_0.down (bind c_30_34_1.down (bind c_30_34_2.down (bind c_30_34_3.down (bind c_30_34_4.down c_30_34_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_0 : PLift (cut 30 35 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_1 : PLift (cut 30 35 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_2 : PLift (cut 30 35 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_3 : PLift (cut 30 35 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_4 : PLift (cut 30 35 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_5 : PLift (cut 30 35 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_6 : PLift (cut 30 35 42 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_35_7 : PLift (rest 30 35 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_35 : Rows 30 35 36 := single (bind c_30_35_0.down (bind c_30_35_1.down (bind c_30_35_2.down (bind c_30_35_3.down (bind c_30_35_4.down (bind c_30_35_5.down (bind c_30_35_6.down c_30_35_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_77 : PLift (many 30 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_77 : Rows 30 77 78 := block c_30_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_87_0 : PLift (cut 30 87 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_87_1 : PLift (cut 30 87 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_87_2 : PLift (cut 30 87 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_87_3 : PLift (cut 30 87 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_87_4 : PLift (rest 30 87 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_87 : Rows 30 87 88 := single (bind c_30_87_0.down (bind c_30_87_1.down (bind c_30_87_2.down (bind c_30_87_3.down c_30_87_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_88_0 : PLift (cut 30 88 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_88_1 : PLift (cut 30 88 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_88_2 : PLift (rest 30 88 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_88 : Rows 30 88 89 := single (bind c_30_88_0.down (bind c_30_88_1.down c_30_88_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_91_0 : PLift (cut 30 91 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_91_1 : PLift (rest 30 91 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_91 : Rows 30 91 92 := single (bind c_30_91_0.down c_30_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_0 : PLift (many 31 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_0 : Rows 31 0 1 := block c_31_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_10 : PLift (many 31 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_10 : Rows 31 10 11 := block c_31_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_17_0 : PLift (cut 31 17 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_17_1 : PLift (cut 31 17 8 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_17_2 : PLift (cut 31 17 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_17_3 : PLift (cut 31 17 28 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_17_4 : PLift (rest 31 17 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_17 : Rows 31 17 18 := single (bind c_31_17_0.down (bind c_31_17_1.down (bind c_31_17_2.down (bind c_31_17_3.down c_31_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_0 : PLift (cut 31 37 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_1 : PLift (cut 31 37 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_2 : PLift (cut 31 37 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_3 : PLift (cut 31 37 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_4 : PLift (cut 31 37 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_5 : PLift (cut 31 37 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_6 : PLift (cut 31 37 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_7 : PLift (cut 31 37 32 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_37_8 : PLift (rest 31 37 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_37 : Rows 31 37 38 := single (bind c_31_37_0.down (bind c_31_37_1.down (bind c_31_37_2.down (bind c_31_37_3.down (bind c_31_37_4.down (bind c_31_37_5.down (bind c_31_37_6.down (bind c_31_37_7.down c_31_37_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_42_0 : PLift (cut 31 42 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_42_1 : PLift (cut 31 42 8 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_42_2 : PLift (rest 31 42 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_42 : Rows 31 42 43 := single (bind c_31_42_0.down (bind c_31_42_1.down c_31_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_44_0 : PLift (cut 31 44 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_44_1 : PLift (rest 31 44 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_44 : Rows 31 44 45 := single (bind c_31_44_0.down c_31_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_80_0 : PLift (cut 31 80 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_80_1 : PLift (cut 31 80 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_80_2 : PLift (cut 31 80 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_80_3 : PLift (cut 31 80 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_80_4 : PLift (rest 31 80 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_80 : Rows 31 80 81 := single (bind c_31_80_0.down (bind c_31_80_1.down (bind c_31_80_2.down (bind c_31_80_3.down c_31_80_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_112_0 : PLift (cut 31 112 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_112_1 : PLift (rest 31 112 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_112 : Rows 31 112 113 := single (bind c_31_112_0.down c_31_112_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_0_0 : PLift (cut 32 0 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_0_1 : PLift (cut 32 0 25 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_0_2 : PLift (rest 32 0 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_0 : Rows 32 0 1 := single (bind c_32_0_0.down (bind c_32_0_1.down c_32_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_5_0 : PLift (cut 32 5 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_5_1 : PLift (cut 32 5 19 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_5_2 : PLift (rest 32 5 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_5 : Rows 32 5 6 := single (bind c_32_5_0.down (bind c_32_5_1.down c_32_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_19_0 : PLift (cut 32 19 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_19_1 : PLift (cut 32 19 13 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_19_2 : PLift (cut 32 19 40 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_19_3 : PLift (rest 32 19 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_19 : Rows 32 19 20 := single (bind c_32_19_0.down (bind c_32_19_1.down (bind c_32_19_2.down c_32_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_46_0 : PLift (cut 32 46 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_46_1 : PLift (cut 32 46 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_46_2 : PLift (rest 32 46 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_46 : Rows 32 46 47 := single (bind c_32_46_0.down (bind c_32_46_1.down c_32_46_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_55 : PLift (many 32 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_55 : Rows 32 55 56 := block c_32_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_56_0 : PLift (cut 32 56 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_56_1 : PLift (rest 32 56 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_56 : Rows 32 56 57 := single (bind c_32_56_0.down c_32_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_62_0 : PLift (cut 32 62 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_62_1 : PLift (cut 32 62 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_62_2 : PLift (rest 32 62 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_62 : Rows 32 62 63 := single (bind c_32_62_0.down (bind c_32_62_1.down c_32_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_16_0 : PLift (cut 33 16 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_16_1 : PLift (cut 33 16 25 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_16_2 : PLift (rest 33 16 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_16 : Rows 33 16 17 := single (bind c_33_16_0.down (bind c_33_16_1.down c_33_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_36_0 : PLift (cut 33 36 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_36_1 : PLift (cut 33 36 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_36_2 : PLift (cut 33 36 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_36_3 : PLift (rest 33 36 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_36 : Rows 33 36 37 := single (bind c_33_36_0.down (bind c_33_36_1.down (bind c_33_36_2.down c_33_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_57_0 : PLift (cut 33 57 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_57_1 : PLift (cut 33 57 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_57_2 : PLift (rest 33 57 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_57 : Rows 33 57 58 := single (bind c_33_57_0.down (bind c_33_57_1.down c_33_57_2.down))

end KThree.SupportBatch3
