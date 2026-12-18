import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_18_0 : PLift (cut 20 18 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_18_1 : PLift (cut 20 18 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_18_2 : PLift (cut 20 18 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_18_3 : PLift (cut 20 18 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_18_4 : PLift (rest 20 18 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_18 : Rows 20 18 19 := single (bind c_20_18_0.down (bind c_20_18_1.down (bind c_20_18_2.down (bind c_20_18_3.down c_20_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_42 : PLift (many 20 42 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_42 : Rows 20 42 44 := block c_20_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_48_0 : PLift (cut 20 48 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_48_1 : PLift (cut 20 48 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_48_2 : PLift (cut 20 48 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_48_3 : PLift (rest 20 48 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_48 : Rows 20 48 49 := single (bind c_20_48_0.down (bind c_20_48_1.down (bind c_20_48_2.down c_20_48_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_0 : PLift (many 21 0 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_0 : Rows 21 0 3 := block c_21_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_8_0 : PLift (cut 21 8 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_8_1 : PLift (cut 21 8 8 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_8_2 : PLift (rest 21 8 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_8 : Rows 21 8 9 := single (bind c_21_8_0.down (bind c_21_8_1.down c_21_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_15_0 : PLift (cut 21 15 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_15_1 : PLift (cut 21 15 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_15_2 : PLift (cut 21 15 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_15_3 : PLift (rest 21 15 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_15 : Rows 21 15 16 := single (bind c_21_15_0.down (bind c_21_15_1.down (bind c_21_15_2.down c_21_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_25_0 : PLift (cut 21 25 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_25_1 : PLift (cut 21 25 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_25_2 : PLift (rest 21 25 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_25 : Rows 21 25 26 := single (bind c_21_25_0.down (bind c_21_25_1.down c_21_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_34_0 : PLift (cut 21 34 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_34_1 : PLift (rest 21 34 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_34 : Rows 21 34 35 := single (bind c_21_34_0.down c_21_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_54_0 : PLift (cut 21 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_54_1 : PLift (rest 21 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_54 : Rows 21 54 55 := single (bind c_21_54_0.down c_21_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_37 : PLift (many 22 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_37 : Rows 22 37 38 := block c_22_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_0 : PLift (many 23 0 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_0 : Rows 23 0 3 := block c_23_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_20_0 : PLift (cut 23 20 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_20_1 : PLift (cut 23 20 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_20_2 : PLift (cut 23 20 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_20_3 : PLift (rest 23 20 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_20 : Rows 23 20 21 := single (bind c_23_20_0.down (bind c_23_20_1.down (bind c_23_20_2.down c_23_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_24_0 : PLift (cut 23 24 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_24_1 : PLift (cut 23 24 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_24_2 : PLift (rest 23 24 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_24 : Rows 23 24 25 := single (bind c_23_24_0.down (bind c_23_24_1.down c_23_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_52_0 : PLift (cut 23 52 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_52_1 : PLift (cut 23 52 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_52_2 : PLift (rest 23 52 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_52 : Rows 23 52 53 := single (bind c_23_52_0.down (bind c_23_52_1.down c_23_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_53_0 : PLift (cut 23 53 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_53_1 : PLift (rest 23 53 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_53 : Rows 23 53 54 := single (bind c_23_53_0.down c_23_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_61_0 : PLift (cut 23 61 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_61_1 : PLift (rest 23 61 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_61 : Rows 23 61 62 := single (bind c_23_61_0.down c_23_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_10 : PLift (many 24 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_10 : Rows 24 10 11 := block c_24_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_28_0 : PLift (cut 24 28 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_28_1 : PLift (cut 24 28 4 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_28_2 : PLift (cut 24 28 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_28_3 : PLift (cut 24 28 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_28_4 : PLift (cut 24 28 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_28_5 : PLift (cut 24 28 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_28_6 : PLift (rest 24 28 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_28 : Rows 24 28 29 := single (bind c_24_28_0.down (bind c_24_28_1.down (bind c_24_28_2.down (bind c_24_28_3.down (bind c_24_28_4.down (bind c_24_28_5.down c_24_28_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_29_0 : PLift (cut 24 29 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_29_1 : PLift (cut 24 29 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_29_2 : PLift (cut 24 29 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_29_3 : PLift (rest 24 29 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_29 : Rows 24 29 30 := single (bind c_24_29_0.down (bind c_24_29_1.down (bind c_24_29_2.down c_24_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_49 : PLift (many 24 49 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_24_49 : Rows 24 49 51 := block c_24_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_2_0 : PLift (cut 25 2 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_2_1 : PLift (cut 25 2 8 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_2_2 : PLift (rest 25 2 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_2 : Rows 25 2 3 := single (bind c_25_2_0.down (bind c_25_2_1.down c_25_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_7_0 : PLift (cut 25 7 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_7_1 : PLift (cut 25 7 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_7_2 : PLift (rest 25 7 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_7 : Rows 25 7 8 := single (bind c_25_7_0.down (bind c_25_7_1.down c_25_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_44_0 : PLift (cut 25 44 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_44_1 : PLift (cut 25 44 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_44_2 : PLift (rest 25 44 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_44 : Rows 25 44 45 := single (bind c_25_44_0.down (bind c_25_44_1.down c_25_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_68_0 : PLift (cut 25 68 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_68_1 : PLift (cut 25 68 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_68_2 : PLift (cut 25 68 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_68_3 : PLift (cut 25 68 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_68_4 : PLift (cut 25 68 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_68_5 : PLift (cut 25 68 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_68_6 : PLift (rest 25 68 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_68 : Rows 25 68 69 := single (bind c_25_68_0.down (bind c_25_68_1.down (bind c_25_68_2.down (bind c_25_68_3.down (bind c_25_68_4.down (bind c_25_68_5.down c_25_68_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_89 : PLift (many 25 89 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_89 : Rows 25 89 92 := block c_25_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_25_0 : PLift (cut 26 25 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_25_1 : PLift (rest 26 25 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_25 : Rows 26 25 26 := single (bind c_26_25_0.down c_26_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_26_0 : PLift (cut 26 26 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_26_1 : PLift (cut 26 26 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_26_2 : PLift (cut 26 26 12 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_26_3 : PLift (cut 26 26 29 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_26_4 : PLift (rest 26 26 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_26 : Rows 26 26 27 := single (bind c_26_26_0.down (bind c_26_26_1.down (bind c_26_26_2.down (bind c_26_26_3.down c_26_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_44_0 : PLift (cut 26 44 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_44_1 : PLift (rest 26 44 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_44 : Rows 26 44 45 := single (bind c_26_44_0.down c_26_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_49_0 : PLift (cut 26 49 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_49_1 : PLift (cut 26 49 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_49_2 : PLift (cut 26 49 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_49_3 : PLift (rest 26 49 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_49 : Rows 26 49 50 := single (bind c_26_49_0.down (bind c_26_49_1.down (bind c_26_49_2.down c_26_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_58_0 : PLift (cut 26 58 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_58_1 : PLift (rest 26 58 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_58 : Rows 26 58 59 := single (bind c_26_58_0.down c_26_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_66 : PLift (many 26 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_66 : Rows 26 66 67 := block c_26_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_103 : PLift (many 26 103 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_103 : Rows 26 103 105 := block c_26_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_24_0 : PLift (cut 27 24 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_24_1 : PLift (rest 27 24 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_24 : Rows 27 24 25 := single (bind c_27_24_0.down c_27_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_42 : PLift (many 27 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_42 : Rows 27 42 43 := block c_27_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_58_0 : PLift (cut 27 58 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_58_1 : PLift (cut 27 58 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_58_2 : PLift (cut 27 58 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_58_3 : PLift (rest 27 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_58 : Rows 27 58 59 := single (bind c_27_58_0.down (bind c_27_58_1.down (bind c_27_58_2.down c_27_58_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_78_0 : PLift (cut 27 78 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_78_1 : PLift (rest 27 78 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_78 : Rows 27 78 79 := single (bind c_27_78_0.down c_27_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_91_0 : PLift (cut 27 91 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_91_1 : PLift (rest 27 91 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_91 : Rows 27 91 92 := single (bind c_27_91_0.down c_27_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_5_0 : PLift (cut 28 5 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_5_1 : PLift (cut 28 5 8 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_5_2 : PLift (cut 28 5 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_5_3 : PLift (rest 28 5 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_5 : Rows 28 5 6 := single (bind c_28_5_0.down (bind c_28_5_1.down (bind c_28_5_2.down c_28_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_6 : PLift (many 28 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_6 : Rows 28 6 7 := block c_28_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_14_0 : PLift (cut 28 14 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_14_1 : PLift (cut 28 14 13 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_14_2 : PLift (rest 28 14 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_14 : Rows 28 14 15 := single (bind c_28_14_0.down (bind c_28_14_1.down c_28_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_22_0 : PLift (cut 28 22 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_22_1 : PLift (cut 28 22 13 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_22_2 : PLift (rest 28 22 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_22 : Rows 28 22 23 := single (bind c_28_22_0.down (bind c_28_22_1.down c_28_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_32_0 : PLift (cut 28 32 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_32_1 : PLift (cut 28 32 8 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_32_2 : PLift (rest 28 32 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_32 : Rows 28 32 33 := single (bind c_28_32_0.down (bind c_28_32_1.down c_28_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_41_0 : PLift (cut 28 41 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_41_1 : PLift (cut 28 41 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_41_2 : PLift (rest 28 41 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_41 : Rows 28 41 42 := single (bind c_28_41_0.down (bind c_28_41_1.down c_28_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_55_0 : PLift (cut 28 55 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_55_1 : PLift (cut 28 55 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_55_2 : PLift (rest 28 55 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_55 : Rows 28 55 56 := single (bind c_28_55_0.down (bind c_28_55_1.down c_28_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_68_0 : PLift (cut 28 68 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_68_1 : PLift (cut 28 68 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_68_2 : PLift (cut 28 68 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_68_3 : PLift (rest 28 68 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_68 : Rows 28 68 69 := single (bind c_28_68_0.down (bind c_28_68_1.down (bind c_28_68_2.down c_28_68_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_78_0 : PLift (cut 28 78 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_78_1 : PLift (cut 28 78 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_78_2 : PLift (cut 28 78 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_78_3 : PLift (cut 28 78 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_78_4 : PLift (rest 28 78 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_78 : Rows 28 78 79 := single (bind c_28_78_0.down (bind c_28_78_1.down (bind c_28_78_2.down (bind c_28_78_3.down c_28_78_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_81_0 : PLift (cut 28 81 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_81_1 : PLift (rest 28 81 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_81 : Rows 28 81 82 := single (bind c_28_81_0.down c_28_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_82_0 : PLift (cut 28 82 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_82_1 : PLift (rest 28 82 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_82 : Rows 28 82 83 := single (bind c_28_82_0.down c_28_82_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_96 : PLift (many 28 96 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_96 : Rows 28 96 99 := block c_28_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_7 : PLift (many 29 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_7 : Rows 29 7 8 := block c_29_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_8 : PLift (many 29 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_8 : Rows 29 8 9 := block c_29_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_22_0 : PLift (cut 29 22 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_22_1 : PLift (cut 29 22 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_22_2 : PLift (cut 29 22 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_22_3 : PLift (cut 29 22 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_22_4 : PLift (cut 29 22 32 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_22_5 : PLift (cut 29 22 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_22_6 : PLift (rest 29 22 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_22 : Rows 29 22 23 := single (bind c_29_22_0.down (bind c_29_22_1.down (bind c_29_22_2.down (bind c_29_22_3.down (bind c_29_22_4.down (bind c_29_22_5.down c_29_22_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_27_0 : PLift (cut 29 27 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_27_1 : PLift (rest 29 27 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_27 : Rows 29 27 28 := single (bind c_29_27_0.down c_29_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_28_0 : PLift (cut 29 28 0 49 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_28_1 : PLift (rest 29 28 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_28 : Rows 29 28 29 := single (bind c_29_28_0.down c_29_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_31_0 : PLift (cut 29 31 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_31_1 : PLift (cut 29 31 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_31_2 : PLift (rest 29 31 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_31 : Rows 29 31 32 := single (bind c_29_31_0.down (bind c_29_31_1.down c_29_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_56_0 : PLift (cut 29 56 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_56_1 : PLift (rest 29 56 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_56 : Rows 29 56 57 := single (bind c_29_56_0.down c_29_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_58 : PLift (many 29 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_58 : Rows 29 58 59 := block c_29_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_69_0 : PLift (cut 29 69 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_69_1 : PLift (cut 29 69 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_69_2 : PLift (rest 29 69 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_69 : Rows 29 69 70 := single (bind c_29_69_0.down (bind c_29_69_1.down c_29_69_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_76_0 : PLift (cut 29 76 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_76_1 : PLift (cut 29 76 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_76_2 : PLift (cut 29 76 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_76_3 : PLift (cut 29 76 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_76_4 : PLift (cut 29 76 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_76_5 : PLift (cut 29 76 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_76_6 : PLift (rest 29 76 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_76 : Rows 29 76 77 := single (bind c_29_76_0.down (bind c_29_76_1.down (bind c_29_76_2.down (bind c_29_76_3.down (bind c_29_76_4.down (bind c_29_76_5.down c_29_76_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_79 : PLift (many 29 79 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_79 : Rows 29 79 82 := block c_29_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_82_0 : PLift (cut 29 82 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_82_1 : PLift (rest 29 82 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_82 : Rows 29 82 83 := single (bind c_29_82_0.down c_29_82_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_29_0 : PLift (cut 30 29 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_29_1 : PLift (cut 30 29 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_29_2 : PLift (cut 30 29 19 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_29_3 : PLift (rest 30 29 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_29 : Rows 30 29 30 := single (bind c_30_29_0.down (bind c_30_29_1.down (bind c_30_29_2.down c_30_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_0 : PLift (cut 30 69 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_1 : PLift (cut 30 69 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_2 : PLift (cut 30 69 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_3 : PLift (cut 30 69 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_4 : PLift (cut 30 69 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_5 : PLift (cut 30 69 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_6 : PLift (cut 30 69 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_7 : PLift (cut 30 69 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_8 : PLift (cut 30 69 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_9 : PLift (cut 30 69 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_69_10 : PLift (rest 30 69 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_69 : Rows 30 69 70 := single (bind c_30_69_0.down (bind c_30_69_1.down (bind c_30_69_2.down (bind c_30_69_3.down (bind c_30_69_4.down (bind c_30_69_5.down (bind c_30_69_6.down (bind c_30_69_7.down (bind c_30_69_8.down (bind c_30_69_9.down c_30_69_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_0 : PLift (cut 30 71 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_1 : PLift (cut 30 71 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_2 : PLift (cut 30 71 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_3 : PLift (cut 30 71 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_4 : PLift (cut 30 71 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_5 : PLift (cut 30 71 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_6 : PLift (cut 30 71 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_71_7 : PLift (rest 30 71 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_71 : Rows 30 71 72 := single (bind c_30_71_0.down (bind c_30_71_1.down (bind c_30_71_2.down (bind c_30_71_3.down (bind c_30_71_4.down (bind c_30_71_5.down (bind c_30_71_6.down c_30_71_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_83_0 : PLift (cut 30 83 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_83_1 : PLift (rest 30 83 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_83 : Rows 30 83 84 := single (bind c_30_83_0.down c_30_83_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_98_0 : PLift (cut 30 98 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_98_1 : PLift (rest 30 98 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_98 : Rows 30 98 99 := single (bind c_30_98_0.down c_30_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_111_0 : PLift (cut 30 111 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_111_1 : PLift (cut 30 111 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_111_2 : PLift (rest 30 111 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_111 : Rows 30 111 112 := single (bind c_30_111_0.down (bind c_30_111_1.down c_30_111_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_20_0 : PLift (cut 31 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_20_1 : PLift (cut 31 20 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_20_2 : PLift (cut 31 20 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_20_3 : PLift (cut 31 20 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_20_4 : PLift (cut 31 20 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_20_5 : PLift (cut 31 20 37 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_20_6 : PLift (rest 31 20 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_20 : Rows 31 20 21 := single (bind c_31_20_0.down (bind c_31_20_1.down (bind c_31_20_2.down (bind c_31_20_3.down (bind c_31_20_4.down (bind c_31_20_5.down c_31_20_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_27_0 : PLift (cut 31 27 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_27_1 : PLift (cut 31 27 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_27_2 : PLift (cut 31 27 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_27_3 : PLift (cut 31 27 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_27_4 : PLift (rest 31 27 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_27 : Rows 31 27 28 := single (bind c_31_27_0.down (bind c_31_27_1.down (bind c_31_27_2.down (bind c_31_27_3.down c_31_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_34_0 : PLift (cut 31 34 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_34_1 : PLift (cut 31 34 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_34_2 : PLift (cut 31 34 22 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_34_3 : PLift (cut 31 34 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_34_4 : PLift (rest 31 34 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_34 : Rows 31 34 35 := single (bind c_31_34_0.down (bind c_31_34_1.down (bind c_31_34_2.down (bind c_31_34_3.down c_31_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_0 : PLift (cut 31 46 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_1 : PLift (cut 31 46 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_2 : PLift (cut 31 46 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_3 : PLift (cut 31 46 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_4 : PLift (cut 31 46 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_5 : PLift (cut 31 46 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_6 : PLift (cut 31 46 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_7 : PLift (cut 31 46 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_46_8 : PLift (rest 31 46 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_46 : Rows 31 46 47 := single (bind c_31_46_0.down (bind c_31_46_1.down (bind c_31_46_2.down (bind c_31_46_3.down (bind c_31_46_4.down (bind c_31_46_5.down (bind c_31_46_6.down (bind c_31_46_7.down c_31_46_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_58_0 : PLift (cut 31 58 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_58_1 : PLift (cut 31 58 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_58_2 : PLift (cut 31 58 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_58_3 : PLift (cut 31 58 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_58_4 : PLift (cut 31 58 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_58_5 : PLift (rest 31 58 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_58 : Rows 31 58 59 := single (bind c_31_58_0.down (bind c_31_58_1.down (bind c_31_58_2.down (bind c_31_58_3.down (bind c_31_58_4.down c_31_58_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_0 : PLift (cut 31 75 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_1 : PLift (cut 31 75 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_2 : PLift (cut 31 75 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_3 : PLift (cut 31 75 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_4 : PLift (cut 31 75 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_5 : PLift (cut 31 75 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_6 : PLift (cut 31 75 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_7 : PLift (cut 31 75 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_75_8 : PLift (rest 31 75 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_75 : Rows 31 75 76 := single (bind c_31_75_0.down (bind c_31_75_1.down (bind c_31_75_2.down (bind c_31_75_3.down (bind c_31_75_4.down (bind c_31_75_5.down (bind c_31_75_6.down (bind c_31_75_7.down c_31_75_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_78_0 : PLift (cut 31 78 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_78_1 : PLift (rest 31 78 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_78 : Rows 31 78 79 := single (bind c_31_78_0.down c_31_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_106_0 : PLift (cut 31 106 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_106_1 : PLift (cut 31 106 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_106_2 : PLift (cut 31 106 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_106_3 : PLift (rest 31 106 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_106 : Rows 31 106 107 := single (bind c_31_106_0.down (bind c_31_106_1.down (bind c_31_106_2.down c_31_106_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_25_0 : PLift (cut 32 25 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_25_1 : PLift (rest 32 25 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_25 : Rows 32 25 26 := single (bind c_32_25_0.down c_32_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_34_0 : PLift (cut 32 34 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_34_1 : PLift (cut 32 34 24 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_34_2 : PLift (rest 32 34 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_34 : Rows 32 34 35 := single (bind c_32_34_0.down (bind c_32_34_1.down c_32_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_39 : PLift (many 32 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_39 : Rows 32 39 40 := block c_32_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_47 : PLift (many 32 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_47 : Rows 32 47 48 := block c_32_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_48_0 : PLift (cut 32 48 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_48_1 : PLift (rest 32 48 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_48 : Rows 32 48 49 := single (bind c_32_48_0.down c_32_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_69_0 : PLift (cut 32 69 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_69_1 : PLift (cut 32 69 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_69_2 : PLift (cut 32 69 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_69_3 : PLift (cut 32 69 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_69_4 : PLift (rest 32 69 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_69 : Rows 32 69 70 := single (bind c_32_69_0.down (bind c_32_69_1.down (bind c_32_69_2.down (bind c_32_69_3.down c_32_69_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_75_0 : PLift (cut 32 75 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_75_1 : PLift (rest 32 75 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_75 : Rows 32 75 76 := single (bind c_32_75_0.down c_32_75_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_112 : PLift (many 32 112 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_112 : Rows 32 112 113 := block c_32_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_22_0 : PLift (cut 33 22 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_22_1 : PLift (cut 33 22 26 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_22_2 : PLift (rest 33 22 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_22 : Rows 33 22 23 := single (bind c_33_22_0.down (bind c_33_22_1.down c_33_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_26_0 : PLift (cut 33 26 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_26_1 : PLift (rest 33 26 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_26 : Rows 33 26 27 := single (bind c_33_26_0.down c_33_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_46_0 : PLift (cut 33 46 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_46_1 : PLift (rest 33 46 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_46 : Rows 33 46 47 := single (bind c_33_46_0.down c_33_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_52 : PLift (many 33 52 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_52 : Rows 33 52 54 := block c_33_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_85 : PLift (many 33 85 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_85 : Rows 33 85 87 := block c_33_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_88 : PLift (many 33 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_88 : Rows 33 88 90 := block c_33_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_90 : PLift (many 33 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_90 : Rows 33 90 92 := block c_33_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_92 : PLift (many 33 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_92 : Rows 33 92 93 := block c_33_92.down

end KThree.SupportBatch3
