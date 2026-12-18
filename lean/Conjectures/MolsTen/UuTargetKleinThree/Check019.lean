import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_6_0 : PLift (cut 20 6 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_6_1 : PLift (rest 20 6 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_6 : Rows 20 6 7 := single (bind c_20_6_0.down c_20_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_17_0 : PLift (cut 20 17 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_17_1 : PLift (cut 20 17 19 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_17_2 : PLift (rest 20 17 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_17 : Rows 20 17 18 := single (bind c_20_17_0.down (bind c_20_17_1.down c_20_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_23_0 : PLift (cut 20 23 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_23_1 : PLift (rest 20 23 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_23 : Rows 20 23 24 := single (bind c_20_23_0.down c_20_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_24 : PLift (many 20 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_24 : Rows 20 24 25 := block c_20_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_32 : PLift (many 20 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_32 : Rows 20 32 33 := block c_20_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_41_0 : PLift (cut 20 41 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_41_1 : PLift (cut 20 41 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_41_2 : PLift (rest 20 41 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_41 : Rows 20 41 42 := single (bind c_20_41_0.down (bind c_20_41_1.down c_20_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_50 : PLift (many 20 50 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_50 : Rows 20 50 55 := block c_20_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_59 : PLift (many 20 59 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_59 : Rows 20 59 60 := block c_20_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_27_0 : PLift (cut 21 27 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_27_1 : PLift (cut 21 27 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_27_2 : PLift (rest 21 27 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_27 : Rows 21 27 28 := single (bind c_21_27_0.down (bind c_21_27_1.down c_21_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_38_0 : PLift (cut 21 38 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_38_1 : PLift (cut 21 38 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_38_2 : PLift (cut 21 38 6 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_38_3 : PLift (rest 21 38 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_38 : Rows 21 38 39 := single (bind c_21_38_0.down (bind c_21_38_1.down (bind c_21_38_2.down c_21_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_52_0 : PLift (cut 21 52 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_52_1 : PLift (cut 21 52 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_52_2 : PLift (rest 21 52 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_52 : Rows 21 52 53 := single (bind c_21_52_0.down (bind c_21_52_1.down c_21_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_66 : PLift (many 21 66 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_66 : Rows 21 66 71 := block c_21_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_14_0 : PLift (cut 22 14 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_14_1 : PLift (rest 22 14 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_14 : Rows 22 14 15 := single (bind c_22_14_0.down c_22_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_21 : PLift (many 23 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_21 : Rows 23 21 22 := block c_23_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_23_0 : PLift (cut 23 23 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_23_1 : PLift (cut 23 23 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_23_2 : PLift (rest 23 23 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_23 : Rows 23 23 24 := single (bind c_23_23_0.down (bind c_23_23_1.down c_23_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_55 : PLift (many 23 55 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_55 : Rows 23 55 59 := block c_23_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_71_0 : PLift (cut 23 71 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_71_1 : PLift (cut 23 71 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_71_2 : PLift (rest 23 71 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_71 : Rows 23 71 72 := single (bind c_23_71_0.down (bind c_23_71_1.down c_23_71_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_11_0 : PLift (cut 24 11 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_11_1 : PLift (cut 24 11 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_11_2 : PLift (cut 24 11 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_11_3 : PLift (cut 24 11 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_11_4 : PLift (rest 24 11 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_11 : Rows 24 11 12 := single (bind c_24_11_0.down (bind c_24_11_1.down (bind c_24_11_2.down (bind c_24_11_3.down c_24_11_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_20_0 : PLift (cut 24 20 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_20_1 : PLift (cut 24 20 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_20_2 : PLift (cut 24 20 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_20_3 : PLift (rest 24 20 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_20 : Rows 24 20 21 := single (bind c_24_20_0.down (bind c_24_20_1.down (bind c_24_20_2.down c_24_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_27_0 : PLift (cut 24 27 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_27_1 : PLift (cut 24 27 21 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_27_2 : PLift (rest 24 27 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_27 : Rows 24 27 28 := single (bind c_24_27_0.down (bind c_24_27_1.down c_24_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_11_0 : PLift (cut 25 11 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_11_1 : PLift (cut 25 11 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_11_2 : PLift (rest 25 11 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_11 : Rows 25 11 12 := single (bind c_25_11_0.down (bind c_25_11_1.down c_25_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_14_0 : PLift (cut 25 14 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_14_1 : PLift (rest 25 14 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_14 : Rows 25 14 15 := single (bind c_25_14_0.down c_25_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_22_0 : PLift (cut 25 22 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_22_1 : PLift (rest 25 22 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_22 : Rows 25 22 23 := single (bind c_25_22_0.down c_25_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_25_0 : PLift (cut 25 25 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_25_1 : PLift (cut 25 25 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_25_2 : PLift (cut 25 25 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_25_3 : PLift (cut 25 25 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_25_4 : PLift (cut 25 25 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_25_5 : PLift (rest 25 25 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_25 : Rows 25 25 26 := single (bind c_25_25_0.down (bind c_25_25_1.down (bind c_25_25_2.down (bind c_25_25_3.down (bind c_25_25_4.down c_25_25_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_38_0 : PLift (cut 25 38 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_38_1 : PLift (cut 25 38 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_38_2 : PLift (rest 25 38 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_38 : Rows 25 38 39 := single (bind c_25_38_0.down (bind c_25_38_1.down c_25_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_50_0 : PLift (cut 25 50 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_50_1 : PLift (rest 25 50 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_50 : Rows 25 50 51 := single (bind c_25_50_0.down c_25_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_51_0 : PLift (cut 25 51 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_51_1 : PLift (rest 25 51 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_51 : Rows 25 51 52 := single (bind c_25_51_0.down c_25_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_59_0 : PLift (cut 25 59 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_59_1 : PLift (rest 25 59 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_59 : Rows 25 59 60 := single (bind c_25_59_0.down c_25_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_60_0 : PLift (cut 25 60 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_60_1 : PLift (rest 25 60 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_60 : Rows 25 60 61 := single (bind c_25_60_0.down c_25_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_80 : PLift (many 25 80 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_80 : Rows 25 80 85 := block c_25_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_95 : PLift (many 25 95 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_95 : Rows 25 95 97 := block c_25_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_100_0 : PLift (cut 25 100 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_100_1 : PLift (rest 25 100 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_100 : Rows 25 100 101 := single (bind c_25_100_0.down c_25_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_36_0 : PLift (cut 26 36 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_36_1 : PLift (cut 26 36 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_36_2 : PLift (cut 26 36 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_36_3 : PLift (rest 26 36 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_36 : Rows 26 36 37 := single (bind c_26_36_0.down (bind c_26_36_1.down (bind c_26_36_2.down c_26_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_60_0 : PLift (cut 26 60 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_60_1 : PLift (rest 26 60 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_60 : Rows 26 60 61 := single (bind c_26_60_0.down c_26_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_63 : PLift (many 26 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_63 : Rows 26 63 64 := block c_26_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_71_0 : PLift (cut 26 71 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_71_1 : PLift (cut 26 71 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_71_2 : PLift (cut 26 71 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_71_3 : PLift (cut 26 71 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_71_4 : PLift (rest 26 71 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_71 : Rows 26 71 72 := single (bind c_26_71_0.down (bind c_26_71_1.down (bind c_26_71_2.down (bind c_26_71_3.down c_26_71_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_82 : PLift (many 26 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_82 : Rows 26 82 84 := block c_26_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_101 : PLift (many 26 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_101 : Rows 26 101 102 := block c_26_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_0 : PLift (many 27 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_0 : Rows 27 0 1 := block c_27_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_5_0 : PLift (cut 27 5 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_5_1 : PLift (rest 27 5 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_5 : Rows 27 5 6 := single (bind c_27_5_0.down c_27_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_29_0 : PLift (cut 27 29 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_29_1 : PLift (cut 27 29 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_29_2 : PLift (cut 27 29 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_29_3 : PLift (cut 27 29 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_29_4 : PLift (rest 27 29 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_29 : Rows 27 29 30 := single (bind c_27_29_0.down (bind c_27_29_1.down (bind c_27_29_2.down (bind c_27_29_3.down c_27_29_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_32 : PLift (many 27 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_32 : Rows 27 32 33 := block c_27_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_41_0 : PLift (cut 27 41 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_41_1 : PLift (cut 27 41 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_41_2 : PLift (rest 27 41 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_41 : Rows 27 41 42 := single (bind c_27_41_0.down (bind c_27_41_1.down c_27_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_48_0 : PLift (cut 27 48 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_48_1 : PLift (rest 27 48 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_48 : Rows 27 48 49 := single (bind c_27_48_0.down c_27_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_49 : PLift (many 27 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_49 : Rows 27 49 50 := block c_27_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_52_0 : PLift (cut 27 52 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_52_1 : PLift (cut 27 52 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_52_2 : PLift (cut 27 52 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_52_3 : PLift (rest 27 52 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_52 : Rows 27 52 53 := single (bind c_27_52_0.down (bind c_27_52_1.down (bind c_27_52_2.down c_27_52_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_60_0 : PLift (cut 27 60 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_60_1 : PLift (cut 27 60 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_60_2 : PLift (cut 27 60 8 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_60_3 : PLift (cut 27 60 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_60_4 : PLift (rest 27 60 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_60 : Rows 27 60 61 := single (bind c_27_60_0.down (bind c_27_60_1.down (bind c_27_60_2.down (bind c_27_60_3.down c_27_60_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_99 : PLift (many 27 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_99 : Rows 27 99 100 := block c_27_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_16_0 : PLift (cut 28 16 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_16_1 : PLift (rest 28 16 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_16 : Rows 28 16 17 := single (bind c_28_16_0.down c_28_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_17_0 : PLift (cut 28 17 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_17_1 : PLift (cut 28 17 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_17_2 : PLift (cut 28 17 26 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_17_3 : PLift (rest 28 17 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_17 : Rows 28 17 18 := single (bind c_28_17_0.down (bind c_28_17_1.down (bind c_28_17_2.down c_28_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_29_0 : PLift (cut 28 29 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_29_1 : PLift (cut 28 29 14 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_29_2 : PLift (rest 28 29 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_29 : Rows 28 29 30 := single (bind c_28_29_0.down (bind c_28_29_1.down c_28_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_33_0 : PLift (cut 28 33 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_33_1 : PLift (cut 28 33 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_33_2 : PLift (cut 28 33 13 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_33_3 : PLift (cut 28 33 34 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_33_4 : PLift (rest 28 33 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_33 : Rows 28 33 34 := single (bind c_28_33_0.down (bind c_28_33_1.down (bind c_28_33_2.down (bind c_28_33_3.down c_28_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_35_0 : PLift (cut 28 35 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_35_1 : PLift (cut 28 35 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_35_2 : PLift (cut 28 35 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_35_3 : PLift (cut 28 35 19 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_35_4 : PLift (rest 28 35 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_35 : Rows 28 35 36 := single (bind c_28_35_0.down (bind c_28_35_1.down (bind c_28_35_2.down (bind c_28_35_3.down c_28_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_53_0 : PLift (cut 28 53 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_53_1 : PLift (cut 28 53 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_53_2 : PLift (cut 28 53 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_53_3 : PLift (rest 28 53 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_53 : Rows 28 53 54 := single (bind c_28_53_0.down (bind c_28_53_1.down (bind c_28_53_2.down c_28_53_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_71_0 : PLift (cut 28 71 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_71_1 : PLift (cut 28 71 5 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_71_2 : PLift (cut 28 71 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_71_3 : PLift (rest 28 71 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_71 : Rows 28 71 72 := single (bind c_28_71_0.down (bind c_28_71_1.down (bind c_28_71_2.down c_28_71_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_75_0 : PLift (cut 28 75 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_75_1 : PLift (rest 28 75 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_75 : Rows 28 75 76 := single (bind c_28_75_0.down c_28_75_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_101 : PLift (many 28 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_101 : Rows 28 101 102 := block c_28_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_38_0 : PLift (cut 29 38 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_38_1 : PLift (cut 29 38 31 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_38_2 : PLift (cut 29 38 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_38_3 : PLift (rest 29 38 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_38 : Rows 29 38 39 := single (bind c_29_38_0.down (bind c_29_38_1.down (bind c_29_38_2.down c_29_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_53_0 : PLift (cut 29 53 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_53_1 : PLift (cut 29 53 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_53_2 : PLift (rest 29 53 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_53 : Rows 29 53 54 := single (bind c_29_53_0.down (bind c_29_53_1.down c_29_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_68_0 : PLift (cut 29 68 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_68_1 : PLift (rest 29 68 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_68 : Rows 29 68 69 := single (bind c_29_68_0.down c_29_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_96 : PLift (many 29 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_96 : Rows 29 96 98 := block c_29_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_104 : PLift (many 29 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_104 : Rows 29 104 105 := block c_29_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_109_0 : PLift (cut 29 109 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_109_1 : PLift (cut 29 109 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_109_2 : PLift (rest 29 109 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_109 : Rows 29 109 110 := single (bind c_29_109_0.down (bind c_29_109_1.down c_29_109_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_9_0 : PLift (cut 30 9 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_9_1 : PLift (rest 30 9 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_9 : Rows 30 9 10 := single (bind c_30_9_0.down c_30_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_15_0 : PLift (cut 30 15 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_15_1 : PLift (cut 30 15 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_15_2 : PLift (cut 30 15 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_15_3 : PLift (cut 30 15 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_15_4 : PLift (cut 30 15 29 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_15_5 : PLift (cut 30 15 38 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_15_6 : PLift (rest 30 15 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_15 : Rows 30 15 16 := single (bind c_30_15_0.down (bind c_30_15_1.down (bind c_30_15_2.down (bind c_30_15_3.down (bind c_30_15_4.down (bind c_30_15_5.down c_30_15_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_59_0 : PLift (cut 30 59 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_59_1 : PLift (cut 30 59 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_59_2 : PLift (cut 30 59 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_59_3 : PLift (cut 30 59 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_59_4 : PLift (rest 30 59 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_59 : Rows 30 59 60 := single (bind c_30_59_0.down (bind c_30_59_1.down (bind c_30_59_2.down (bind c_30_59_3.down c_30_59_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_67_0 : PLift (cut 30 67 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_67_1 : PLift (cut 30 67 7 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_67_2 : PLift (cut 30 67 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_67_3 : PLift (cut 30 67 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_67_4 : PLift (cut 30 67 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_67_5 : PLift (rest 30 67 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_67 : Rows 30 67 68 := single (bind c_30_67_0.down (bind c_30_67_1.down (bind c_30_67_2.down (bind c_30_67_3.down (bind c_30_67_4.down c_30_67_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_0 : PLift (cut 30 72 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_1 : PLift (cut 30 72 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_2 : PLift (cut 30 72 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_3 : PLift (cut 30 72 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_4 : PLift (cut 30 72 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_5 : PLift (cut 30 72 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_6 : PLift (cut 30 72 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_7 : PLift (cut 30 72 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_72_8 : PLift (rest 30 72 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_72 : Rows 30 72 73 := single (bind c_30_72_0.down (bind c_30_72_1.down (bind c_30_72_2.down (bind c_30_72_3.down (bind c_30_72_4.down (bind c_30_72_5.down (bind c_30_72_6.down (bind c_30_72_7.down c_30_72_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_92 : PLift (many 30 92 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_92 : Rows 30 92 94 := block c_30_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_94_0 : PLift (cut 30 94 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_94_1 : PLift (rest 30 94 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_94 : Rows 30 94 95 := single (bind c_30_94_0.down c_30_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_95_0 : PLift (cut 30 95 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_95_1 : PLift (cut 30 95 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_95_2 : PLift (rest 30 95 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_95 : Rows 30 95 96 := single (bind c_30_95_0.down (bind c_30_95_1.down c_30_95_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_0 : PLift (cut 31 2 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_1 : PLift (cut 31 2 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_2 : PLift (cut 31 2 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_3 : PLift (cut 31 2 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_4 : PLift (cut 31 2 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_5 : PLift (cut 31 2 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_6 : PLift (cut 31 2 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_2_7 : PLift (rest 31 2 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_2 : Rows 31 2 3 := single (bind c_31_2_0.down (bind c_31_2_1.down (bind c_31_2_2.down (bind c_31_2_3.down (bind c_31_2_4.down (bind c_31_2_5.down (bind c_31_2_6.down c_31_2_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_6_0 : PLift (cut 31 6 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_6_1 : PLift (cut 31 6 9 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_6_2 : PLift (cut 31 6 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_6_3 : PLift (rest 31 6 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_6 : Rows 31 6 7 := single (bind c_31_6_0.down (bind c_31_6_1.down (bind c_31_6_2.down c_31_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_30_0 : PLift (cut 31 30 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_30_1 : PLift (cut 31 30 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_30_2 : PLift (cut 31 30 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_30_3 : PLift (cut 31 30 27 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_30_4 : PLift (rest 31 30 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_30 : Rows 31 30 31 := single (bind c_31_30_0.down (bind c_31_30_1.down (bind c_31_30_2.down (bind c_31_30_3.down c_31_30_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_50_0 : PLift (cut 31 50 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_50_1 : PLift (cut 31 50 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_50_2 : PLift (cut 31 50 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_50_3 : PLift (cut 31 50 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_50_4 : PLift (cut 31 50 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_50_5 : PLift (rest 31 50 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_50 : Rows 31 50 51 := single (bind c_31_50_0.down (bind c_31_50_1.down (bind c_31_50_2.down (bind c_31_50_3.down (bind c_31_50_4.down c_31_50_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_0 : PLift (cut 31 64 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_1 : PLift (cut 31 64 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_2 : PLift (cut 31 64 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_3 : PLift (cut 31 64 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_4 : PLift (cut 31 64 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_5 : PLift (cut 31 64 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_6 : PLift (cut 31 64 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_7 : PLift (cut 31 64 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_8 : PLift (cut 31 64 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_64_9 : PLift (rest 31 64 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_64 : Rows 31 64 65 := single (bind c_31_64_0.down (bind c_31_64_1.down (bind c_31_64_2.down (bind c_31_64_3.down (bind c_31_64_4.down (bind c_31_64_5.down (bind c_31_64_6.down (bind c_31_64_7.down (bind c_31_64_8.down c_31_64_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_0 : PLift (cut 31 74 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_1 : PLift (cut 31 74 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_2 : PLift (cut 31 74 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_3 : PLift (cut 31 74 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_4 : PLift (cut 31 74 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_5 : PLift (cut 31 74 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_6 : PLift (cut 31 74 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_7 : PLift (cut 31 74 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_8 : PLift (cut 31 74 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_74_9 : PLift (rest 31 74 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_74 : Rows 31 74 75 := single (bind c_31_74_0.down (bind c_31_74_1.down (bind c_31_74_2.down (bind c_31_74_3.down (bind c_31_74_4.down (bind c_31_74_5.down (bind c_31_74_6.down (bind c_31_74_7.down (bind c_31_74_8.down c_31_74_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_77 : PLift (many 31 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_77 : Rows 31 77 78 := block c_31_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_79 : PLift (many 31 79 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_31_79 : Rows 31 79 80 := block c_31_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_93_0 : PLift (cut 31 93 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_93_1 : PLift (cut 31 93 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_93_2 : PLift (rest 31 93 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_93 : Rows 31 93 94 := single (bind c_31_93_0.down (bind c_31_93_1.down c_31_93_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_7_0 : PLift (cut 32 7 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_7_1 : PLift (cut 32 7 15 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_7_2 : PLift (rest 32 7 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_7 : Rows 32 7 8 := single (bind c_32_7_0.down (bind c_32_7_1.down c_32_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_10 : PLift (many 32 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_10 : Rows 32 10 11 := block c_32_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_28_0 : PLift (cut 32 28 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_28_1 : PLift (rest 32 28 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_28 : Rows 32 28 29 := single (bind c_32_28_0.down c_32_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_58_0 : PLift (cut 32 58 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_58_1 : PLift (rest 32 58 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_58 : Rows 32 58 59 := single (bind c_32_58_0.down c_32_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_77 : PLift (many 32 77 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_77 : Rows 32 77 80 := block c_32_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_92_0 : PLift (cut 32 92 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_92_1 : PLift (rest 32 92 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_92 : Rows 32 92 93 := single (bind c_32_92_0.down c_32_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_105 : PLift (many 32 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_105 : Rows 32 105 106 := block c_32_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_6_0 : PLift (cut 33 6 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_6_1 : PLift (rest 33 6 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_6 : Rows 33 6 7 := single (bind c_33_6_0.down c_33_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_29_0 : PLift (cut 33 29 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_29_1 : PLift (cut 33 29 18 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_29_2 : PLift (cut 33 29 35 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_29_3 : PLift (rest 33 29 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_29 : Rows 33 29 30 := single (bind c_33_29_0.down (bind c_33_29_1.down (bind c_33_29_2.down c_33_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_39_0 : PLift (cut 33 39 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_39_1 : PLift (cut 33 39 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_39_2 : PLift (cut 33 39 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_39_3 : PLift (cut 33 39 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_39_4 : PLift (cut 33 39 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_39_5 : PLift (rest 33 39 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_39 : Rows 33 39 40 := single (bind c_33_39_0.down (bind c_33_39_1.down (bind c_33_39_2.down (bind c_33_39_3.down (bind c_33_39_4.down c_33_39_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_47 : PLift (many 33 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_47 : Rows 33 47 48 := block c_33_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_69_0 : PLift (cut 33 69 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_69_1 : PLift (cut 33 69 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_69_2 : PLift (cut 33 69 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_69_3 : PLift (rest 33 69 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_69 : Rows 33 69 70 := single (bind c_33_69_0.down (bind c_33_69_1.down (bind c_33_69_2.down c_33_69_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_100 : PLift (many 33 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_100 : Rows 33 100 101 := block c_33_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_110_0 : PLift (cut 33 110 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_110_1 : PLift (rest 33 110 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_110 : Rows 33 110 111 := single (bind c_33_110_0.down c_33_110_1.down)

end KThree.SupportBatch3
