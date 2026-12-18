import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_4_0 : PLift (cut 0 4 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_4_1 : PLift (rest 0 4 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_4 : Rows 0 4 5 := single (bind c_0_4_0.down c_0_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_19_0 : PLift (cut 0 19 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_19_1 : PLift (rest 0 19 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_19 : Rows 0 19 20 := single (bind c_0_19_0.down c_0_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_26_0 : PLift (cut 0 26 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_26_1 : PLift (cut 0 26 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_26_2 : PLift (cut 0 26 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_26_3 : PLift (cut 0 26 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_26_4 : PLift (rest 0 26 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_26 : Rows 0 26 27 := single (bind c_0_26_0.down (bind c_0_26_1.down (bind c_0_26_2.down (bind c_0_26_3.down c_0_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_39 : PLift (many 0 39 7 = true) := ⟨batched (by decide +kernel)⟩
theorem r_0_39 : Rows 0 39 46 := block c_0_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_1 : PLift (many 1 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_1 : Rows 1 1 2 := block c_1_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_26_0 : PLift (cut 1 26 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_26_1 : PLift (rest 1 26 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_26 : Rows 1 26 27 := single (bind c_1_26_0.down c_1_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_37 : PLift (many 1 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_37 : Rows 1 37 38 := block c_1_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_43_0 : PLift (cut 1 43 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_43_1 : PLift (rest 1 43 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_43 : Rows 1 43 44 := single (bind c_1_43_0.down c_1_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_81 : PLift (many 1 81 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_81 : Rows 1 81 84 := block c_1_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_86 : PLift (many 1 86 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_86 : Rows 1 86 87 := block c_1_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_2_0 : PLift (cut 2 2 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_2_1 : PLift (rest 2 2 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_2 : Rows 2 2 3 := single (bind c_2_2_0.down c_2_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_10_0 : PLift (cut 2 10 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_10_1 : PLift (rest 2 10 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_10 : Rows 2 10 11 := single (bind c_2_10_0.down c_2_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_18_0 : PLift (cut 2 18 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_18_1 : PLift (cut 2 18 21 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_18_2 : PLift (rest 2 18 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_18 : Rows 2 18 19 := single (bind c_2_18_0.down (bind c_2_18_1.down c_2_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_54 : PLift (many 2 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_54 : Rows 2 54 55 := block c_2_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_77 : PLift (many 2 77 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_77 : Rows 2 77 79 := block c_2_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_10_0 : PLift (cut 3 10 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_10_1 : PLift (rest 3 10 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_10 : Rows 3 10 11 := single (bind c_3_10_0.down c_3_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_14_0 : PLift (cut 3 14 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_14_1 : PLift (cut 3 14 19 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_14_2 : PLift (rest 3 14 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_14 : Rows 3 14 15 := single (bind c_3_14_0.down (bind c_3_14_1.down c_3_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_28_0 : PLift (cut 3 28 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_28_1 : PLift (cut 3 28 15 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_28_2 : PLift (cut 3 28 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_28_3 : PLift (rest 3 28 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_28 : Rows 3 28 29 := single (bind c_3_28_0.down (bind c_3_28_1.down (bind c_3_28_2.down c_3_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_29_0 : PLift (cut 3 29 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_29_1 : PLift (cut 3 29 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_29_2 : PLift (rest 3 29 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_29 : Rows 3 29 30 := single (bind c_3_29_0.down (bind c_3_29_1.down c_3_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_38 : PLift (many 3 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_38 : Rows 3 38 39 := block c_3_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_54_0 : PLift (cut 3 54 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_54_1 : PLift (rest 3 54 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_54 : Rows 3 54 55 := single (bind c_3_54_0.down c_3_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_60 : PLift (many 3 60 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_60 : Rows 3 60 62 := block c_3_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_76 : PLift (many 3 76 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_76 : Rows 3 76 79 := block c_3_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_95 : PLift (many 3 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_95 : Rows 3 95 96 := block c_3_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_14_0 : PLift (cut 4 14 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_14_1 : PLift (cut 4 14 10 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_14_2 : PLift (rest 4 14 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_14 : Rows 4 14 15 := single (bind c_4_14_0.down (bind c_4_14_1.down c_4_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_21 : PLift (many 4 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_21 : Rows 4 21 22 := block c_4_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_3_0 : PLift (cut 5 3 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_3_1 : PLift (rest 5 3 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_3 : Rows 5 3 4 := single (bind c_5_3_0.down c_5_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_34_0 : PLift (cut 5 34 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_34_1 : PLift (rest 5 34 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_34 : Rows 5 34 35 := single (bind c_5_34_0.down c_5_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_36_0 : PLift (cut 5 36 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_36_1 : PLift (cut 5 36 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_36_2 : PLift (rest 5 36 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_36 : Rows 5 36 37 := single (bind c_5_36_0.down (bind c_5_36_1.down c_5_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_48_0 : PLift (cut 5 48 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_48_1 : PLift (cut 5 48 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_48_2 : PLift (cut 5 48 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_48_3 : PLift (rest 5 48 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_48 : Rows 5 48 49 := single (bind c_5_48_0.down (bind c_5_48_1.down (bind c_5_48_2.down c_5_48_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_81 : PLift (many 5 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_81 : Rows 5 81 82 := block c_5_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_90 : PLift (many 5 90 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_90 : Rows 5 90 94 := block c_5_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_100_0 : PLift (cut 5 100 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_100_1 : PLift (rest 5 100 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_100 : Rows 5 100 101 := single (bind c_5_100_0.down c_5_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_1_0 : PLift (cut 6 1 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_1_1 : PLift (rest 6 1 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_1 : Rows 6 1 2 := single (bind c_6_1_0.down c_6_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_9 : PLift (many 6 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_9 : Rows 6 9 10 := block c_6_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_11_0 : PLift (cut 6 11 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_11_1 : PLift (rest 6 11 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_11 : Rows 6 11 12 := single (bind c_6_11_0.down c_6_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_16_0 : PLift (cut 6 16 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_16_1 : PLift (cut 6 16 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_16_2 : PLift (cut 6 16 31 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_16_3 : PLift (rest 6 16 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_16 : Rows 6 16 17 := single (bind c_6_16_0.down (bind c_6_16_1.down (bind c_6_16_2.down c_6_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_17_0 : PLift (cut 6 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_17_1 : PLift (cut 6 17 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_17_2 : PLift (rest 6 17 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_17 : Rows 6 17 18 := single (bind c_6_17_0.down (bind c_6_17_1.down c_6_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_0 : PLift (cut 7 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_1 : PLift (cut 7 0 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_2 : PLift (cut 7 0 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_3 : PLift (cut 7 0 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_4 : PLift (cut 7 0 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_5 : PLift (cut 7 0 20 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_6 : PLift (cut 7 0 33 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_0_7 : PLift (rest 7 0 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_0 : Rows 7 0 1 := single (bind c_7_0_0.down (bind c_7_0_1.down (bind c_7_0_2.down (bind c_7_0_3.down (bind c_7_0_4.down (bind c_7_0_5.down (bind c_7_0_6.down c_7_0_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_0 : PLift (cut 7 2 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_1 : PLift (cut 7 2 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_2 : PLift (cut 7 2 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_3 : PLift (cut 7 2 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_4 : PLift (cut 7 2 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_5 : PLift (cut 7 2 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_6 : PLift (cut 7 2 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_7 : PLift (cut 7 2 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_8 : PLift (cut 7 2 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_9 : PLift (cut 7 2 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_10 : PLift (cut 7 2 29 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_2_11 : PLift (rest 7 2 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_2 : Rows 7 2 3 := single (bind c_7_2_0.down (bind c_7_2_1.down (bind c_7_2_2.down (bind c_7_2_3.down (bind c_7_2_4.down (bind c_7_2_5.down (bind c_7_2_6.down (bind c_7_2_7.down (bind c_7_2_8.down (bind c_7_2_9.down (bind c_7_2_10.down c_7_2_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_7_0 : PLift (cut 7 7 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_7_1 : PLift (rest 7 7 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_7 : Rows 7 7 8 := single (bind c_7_7_0.down c_7_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_23_0 : PLift (cut 7 23 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_23_1 : PLift (cut 7 23 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_23_2 : PLift (cut 7 23 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_23_3 : PLift (cut 7 23 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_23_4 : PLift (rest 7 23 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_23 : Rows 7 23 24 := single (bind c_7_23_0.down (bind c_7_23_1.down (bind c_7_23_2.down (bind c_7_23_3.down c_7_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_29_0 : PLift (cut 7 29 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_29_1 : PLift (cut 7 29 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_29_2 : PLift (cut 7 29 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_29_3 : PLift (cut 7 29 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_29_4 : PLift (cut 7 29 20 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_29_5 : PLift (rest 7 29 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_29 : Rows 7 29 30 := single (bind c_7_29_0.down (bind c_7_29_1.down (bind c_7_29_2.down (bind c_7_29_3.down (bind c_7_29_4.down c_7_29_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_34_0 : PLift (cut 7 34 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_34_1 : PLift (cut 7 34 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_34_2 : PLift (rest 7 34 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_34 : Rows 7 34 35 := single (bind c_7_34_0.down (bind c_7_34_1.down c_7_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_48 : PLift (many 7 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_48 : Rows 7 48 49 := block c_7_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_59_0 : PLift (cut 7 59 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_59_1 : PLift (cut 7 59 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_59_2 : PLift (cut 7 59 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_59_3 : PLift (cut 7 59 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_59_4 : PLift (cut 7 59 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_59_5 : PLift (rest 7 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_59 : Rows 7 59 60 := single (bind c_7_59_0.down (bind c_7_59_1.down (bind c_7_59_2.down (bind c_7_59_3.down (bind c_7_59_4.down c_7_59_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_73 : PLift (many 7 73 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_73 : Rows 7 73 74 := block c_7_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_90 : PLift (many 7 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_90 : Rows 7 90 91 := block c_7_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_8_0 : PLift (cut 8 8 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_8_1 : PLift (rest 8 8 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_8 : Rows 8 8 9 := single (bind c_8_8_0.down c_8_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_32_0 : PLift (cut 8 32 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_32_1 : PLift (cut 8 32 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_32_2 : PLift (cut 8 32 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_32_3 : PLift (cut 8 32 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_32_4 : PLift (cut 8 32 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_32_5 : PLift (cut 8 32 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_32_6 : PLift (rest 8 32 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_32 : Rows 8 32 33 := single (bind c_8_32_0.down (bind c_8_32_1.down (bind c_8_32_2.down (bind c_8_32_3.down (bind c_8_32_4.down (bind c_8_32_5.down c_8_32_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_2_0 : PLift (cut 9 2 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_2_1 : PLift (cut 9 2 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_2_2 : PLift (cut 9 2 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_2_3 : PLift (cut 9 2 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_2_4 : PLift (cut 9 2 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_2_5 : PLift (cut 9 2 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_2_6 : PLift (rest 9 2 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_2 : Rows 9 2 3 := single (bind c_9_2_0.down (bind c_9_2_1.down (bind c_9_2_2.down (bind c_9_2_3.down (bind c_9_2_4.down (bind c_9_2_5.down c_9_2_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_3_0 : PLift (cut 9 3 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_3_1 : PLift (cut 9 3 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_3_2 : PLift (cut 9 3 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_3_3 : PLift (rest 9 3 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_3 : Rows 9 3 4 := single (bind c_9_3_0.down (bind c_9_3_1.down (bind c_9_3_2.down c_9_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_5_0 : PLift (cut 9 5 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_5_1 : PLift (cut 9 5 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_5_2 : PLift (rest 9 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_5 : Rows 9 5 6 := single (bind c_9_5_0.down (bind c_9_5_1.down c_9_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_11 : PLift (many 9 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_11 : Rows 9 11 12 := block c_9_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_12_0 : PLift (cut 9 12 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_12_1 : PLift (cut 9 12 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_12_2 : PLift (rest 9 12 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_12 : Rows 9 12 13 := single (bind c_9_12_0.down (bind c_9_12_1.down c_9_12_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_21_0 : PLift (cut 9 21 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_21_1 : PLift (rest 9 21 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_21 : Rows 9 21 22 := single (bind c_9_21_0.down c_9_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_42 : PLift (many 9 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_42 : Rows 9 42 43 := block c_9_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_69_0 : PLift (cut 9 69 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_69_1 : PLift (rest 9 69 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_69 : Rows 9 69 70 := single (bind c_9_69_0.down c_9_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_76 : PLift (many 9 76 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_76 : Rows 9 76 80 := block c_9_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_90 : PLift (many 9 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_90 : Rows 9 90 92 := block c_9_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_101 : PLift (many 9 101 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_101 : Rows 9 101 103 := block c_9_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_2_0 : PLift (cut 10 2 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_2_1 : PLift (cut 10 2 2 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_2_2 : PLift (cut 10 2 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_2_3 : PLift (cut 10 2 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_2_4 : PLift (cut 10 2 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_2_5 : PLift (rest 10 2 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_2 : Rows 10 2 3 := single (bind c_10_2_0.down (bind c_10_2_1.down (bind c_10_2_2.down (bind c_10_2_3.down (bind c_10_2_4.down c_10_2_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_7_0 : PLift (cut 10 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_7_1 : PLift (cut 10 7 5 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_7_2 : PLift (rest 10 7 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_7 : Rows 10 7 8 := single (bind c_10_7_0.down (bind c_10_7_1.down c_10_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_16_0 : PLift (cut 10 16 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_16_1 : PLift (cut 10 16 24 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_16_2 : PLift (rest 10 16 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_16 : Rows 10 16 17 := single (bind c_10_16_0.down (bind c_10_16_1.down c_10_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_45 : PLift (many 10 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_45 : Rows 10 45 47 := block c_10_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_50_0 : PLift (cut 10 50 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_50_1 : PLift (rest 10 50 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_50 : Rows 10 50 51 := single (bind c_10_50_0.down c_10_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_76 : PLift (many 10 76 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_76 : Rows 10 76 79 := block c_10_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_81 : PLift (many 10 81 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_81 : Rows 10 81 83 := block c_10_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_83 : PLift (many 10 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_83 : Rows 10 83 84 := block c_10_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_40 : PLift (many 11 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_40 : Rows 11 40 41 := block c_11_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_42_0 : PLift (cut 11 42 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_42_1 : PLift (cut 11 42 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_42_2 : PLift (cut 11 42 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_42_3 : PLift (rest 11 42 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_42 : Rows 11 42 43 := single (bind c_11_42_0.down (bind c_11_42_1.down (bind c_11_42_2.down c_11_42_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_54_0 : PLift (cut 11 54 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_54_1 : PLift (cut 11 54 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_54_2 : PLift (cut 11 54 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_54_3 : PLift (rest 11 54 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_54 : Rows 11 54 55 := single (bind c_11_54_0.down (bind c_11_54_1.down (bind c_11_54_2.down c_11_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_0 : PLift (cut 12 0 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_1 : PLift (cut 12 0 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_2 : PLift (cut 12 0 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_3 : PLift (cut 12 0 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_4 : PLift (cut 12 0 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_5 : PLift (cut 12 0 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_6 : PLift (cut 12 0 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_7 : PLift (cut 12 0 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_0_8 : PLift (rest 12 0 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_0 : Rows 12 0 1 := single (bind c_12_0_0.down (bind c_12_0_1.down (bind c_12_0_2.down (bind c_12_0_3.down (bind c_12_0_4.down (bind c_12_0_5.down (bind c_12_0_6.down (bind c_12_0_7.down c_12_0_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_6 : PLift (many 12 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_6 : Rows 12 6 7 := block c_12_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_8_0 : PLift (cut 12 8 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_8_1 : PLift (rest 12 8 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_8 : Rows 12 8 9 := single (bind c_12_8_0.down c_12_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_38_0 : PLift (cut 12 38 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_38_1 : PLift (rest 12 38 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_38 : Rows 12 38 39 := single (bind c_12_38_0.down c_12_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_41_0 : PLift (cut 12 41 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_41_1 : PLift (cut 12 41 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_41_2 : PLift (rest 12 41 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_41 : Rows 12 41 42 := single (bind c_12_41_0.down (bind c_12_41_1.down c_12_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_82 : PLift (many 12 82 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_82 : Rows 12 82 87 := block c_12_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_97 : PLift (many 12 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_97 : Rows 12 97 98 := block c_12_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_9 : PLift (many 13 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_9 : Rows 13 9 10 := block c_13_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_11_0 : PLift (cut 13 11 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_11_1 : PLift (rest 13 11 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_11 : Rows 13 11 12 := single (bind c_13_11_0.down c_13_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_15_0 : PLift (cut 13 15 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_15_1 : PLift (cut 13 15 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_15_2 : PLift (cut 13 15 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_15_3 : PLift (cut 13 15 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_15_4 : PLift (rest 13 15 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_15 : Rows 13 15 16 := single (bind c_13_15_0.down (bind c_13_15_1.down (bind c_13_15_2.down (bind c_13_15_3.down c_13_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_0 : PLift (cut 13 22 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_1 : PLift (cut 13 22 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_2 : PLift (cut 13 22 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_3 : PLift (cut 13 22 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_4 : PLift (cut 13 22 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_5 : PLift (cut 13 22 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_6 : PLift (cut 13 22 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_22_7 : PLift (rest 13 22 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_22 : Rows 13 22 23 := single (bind c_13_22_0.down (bind c_13_22_1.down (bind c_13_22_2.down (bind c_13_22_3.down (bind c_13_22_4.down (bind c_13_22_5.down (bind c_13_22_6.down c_13_22_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_45_0 : PLift (cut 13 45 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_45_1 : PLift (rest 13 45 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_45 : Rows 13 45 46 := single (bind c_13_45_0.down c_13_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_94 : PLift (many 13 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_94 : Rows 13 94 95 := block c_13_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_99 : PLift (many 13 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_99 : Rows 13 99 100 := block c_13_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_8_0 : PLift (cut 14 8 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_8_1 : PLift (rest 14 8 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_8 : Rows 14 8 9 := single (bind c_14_8_0.down c_14_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_33_0 : PLift (cut 14 33 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_33_1 : PLift (cut 14 33 7 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_33_2 : PLift (rest 14 33 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_33 : Rows 14 33 34 := single (bind c_14_33_0.down (bind c_14_33_1.down c_14_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_55 : PLift (many 14 55 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_55 : Rows 14 55 63 := block c_14_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_7_0 : PLift (cut 15 7 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_7_1 : PLift (rest 15 7 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_7 : Rows 15 7 8 := single (bind c_15_7_0.down c_15_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_36 : PLift (many 15 36 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_36 : Rows 15 36 40 := block c_15_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_40 : PLift (many 15 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_40 : Rows 15 40 41 := block c_15_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_76 : PLift (many 15 76 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_76 : Rows 15 76 80 := block c_15_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_3_0 : PLift (cut 16 3 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_3_1 : PLift (rest 16 3 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_3 : Rows 16 3 4 := single (bind c_16_3_0.down c_16_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_35_0 : PLift (cut 16 35 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_35_1 : PLift (rest 16 35 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_35 : Rows 16 35 36 := single (bind c_16_35_0.down c_16_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_39_0 : PLift (cut 16 39 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_39_1 : PLift (rest 16 39 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_39 : Rows 16 39 40 := single (bind c_16_39_0.down c_16_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_43_0 : PLift (cut 16 43 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_43_1 : PLift (cut 16 43 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_43_2 : PLift (rest 16 43 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_43 : Rows 16 43 44 := single (bind c_16_43_0.down (bind c_16_43_1.down c_16_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_50_0 : PLift (cut 16 50 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_50_1 : PLift (cut 16 50 5 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_50_2 : PLift (rest 16 50 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_50 : Rows 16 50 51 := single (bind c_16_50_0.down (bind c_16_50_1.down c_16_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_51_0 : PLift (cut 16 51 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_51_1 : PLift (cut 16 51 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_51_2 : PLift (cut 16 51 2 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_51_3 : PLift (cut 16 51 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_51_4 : PLift (cut 16 51 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_51_5 : PLift (rest 16 51 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_51 : Rows 16 51 52 := single (bind c_16_51_0.down (bind c_16_51_1.down (bind c_16_51_2.down (bind c_16_51_3.down (bind c_16_51_4.down c_16_51_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_58 : PLift (many 16 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_58 : Rows 16 58 59 := block c_16_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_77 : PLift (many 16 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_77 : Rows 16 77 78 := block c_16_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_84_0 : PLift (cut 16 84 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_84_1 : PLift (rest 16 84 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_84 : Rows 16 84 85 := single (bind c_16_84_0.down c_16_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_27_0 : PLift (cut 17 27 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_27_1 : PLift (cut 17 27 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_27_2 : PLift (rest 17 27 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_27 : Rows 17 27 28 := single (bind c_17_27_0.down (bind c_17_27_1.down c_17_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_38_0 : PLift (cut 17 38 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_38_1 : PLift (cut 17 38 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_38_2 : PLift (rest 17 38 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_38 : Rows 17 38 39 := single (bind c_17_38_0.down (bind c_17_38_1.down c_17_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_49_0 : PLift (cut 17 49 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_49_1 : PLift (cut 17 49 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_49_2 : PLift (cut 17 49 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_49_3 : PLift (cut 17 49 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_49_4 : PLift (rest 17 49 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_49 : Rows 17 49 50 := single (bind c_17_49_0.down (bind c_17_49_1.down (bind c_17_49_2.down (bind c_17_49_3.down c_17_49_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_62_0 : PLift (cut 17 62 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_62_1 : PLift (cut 17 62 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_62_2 : PLift (cut 17 62 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_62_3 : PLift (cut 17 62 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_62_4 : PLift (rest 17 62 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_62 : Rows 17 62 63 := single (bind c_17_62_0.down (bind c_17_62_1.down (bind c_17_62_2.down (bind c_17_62_3.down c_17_62_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_98_0 : PLift (cut 17 98 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_98_1 : PLift (cut 17 98 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_98_2 : PLift (cut 17 98 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_98_3 : PLift (rest 17 98 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_98 : Rows 17 98 99 := single (bind c_17_98_0.down (bind c_17_98_1.down (bind c_17_98_2.down c_17_98_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_99 : PLift (many 17 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_99 : Rows 17 99 100 := block c_17_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_2_0 : PLift (cut 18 2 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_2_1 : PLift (cut 18 2 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_2_2 : PLift (rest 18 2 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_2 : Rows 18 2 3 := single (bind c_18_2_0.down (bind c_18_2_1.down c_18_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_33_0 : PLift (cut 18 33 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_33_1 : PLift (rest 18 33 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_33 : Rows 18 33 34 := single (bind c_18_33_0.down c_18_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_36 : PLift (many 18 36 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_36 : Rows 18 36 42 := block c_18_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_20_0 : PLift (cut 19 20 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_20_1 : PLift (cut 19 20 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_20_2 : PLift (cut 19 20 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_20_3 : PLift (cut 19 20 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_20_4 : PLift (cut 19 20 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_20_5 : PLift (cut 19 20 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_20_6 : PLift (rest 19 20 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_20 : Rows 19 20 21 := single (bind c_19_20_0.down (bind c_19_20_1.down (bind c_19_20_2.down (bind c_19_20_3.down (bind c_19_20_4.down (bind c_19_20_5.down c_19_20_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_25_0 : PLift (cut 19 25 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_25_1 : PLift (cut 19 25 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_25_2 : PLift (cut 19 25 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_25_3 : PLift (rest 19 25 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_25 : Rows 19 25 26 := single (bind c_19_25_0.down (bind c_19_25_1.down (bind c_19_25_2.down c_19_25_3.down)))

end KThree.SupportBatch3
