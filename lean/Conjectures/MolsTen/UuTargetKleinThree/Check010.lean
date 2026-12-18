import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_30_0 : PLift (cut 0 30 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_30_1 : PLift (rest 0 30 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_30 : Rows 0 30 31 := single (bind c_0_30_0.down c_0_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_3 : PLift (many 1 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_3 : Rows 1 3 4 := block c_1_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_31_0 : PLift (cut 1 31 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_31_1 : PLift (cut 1 31 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_31_2 : PLift (rest 1 31 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_31 : Rows 1 31 32 := single (bind c_1_31_0.down (bind c_1_31_1.down c_1_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_46 : PLift (many 1 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_46 : Rows 1 46 47 := block c_1_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_61_0 : PLift (cut 1 61 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_61_1 : PLift (rest 1 61 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_61 : Rows 1 61 62 := single (bind c_1_61_0.down c_1_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_84 : PLift (many 1 84 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_84 : Rows 1 84 86 := block c_1_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_90 : PLift (many 1 90 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_90 : Rows 1 90 93 := block c_1_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_5 : PLift (many 2 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_5 : Rows 2 5 6 := block c_2_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_40_0 : PLift (cut 2 40 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_40_1 : PLift (rest 2 40 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_40 : Rows 2 40 41 := single (bind c_2_40_0.down c_2_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_60 : PLift (many 2 60 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_60 : Rows 2 60 62 := block c_2_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_90 : PLift (many 2 90 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_90 : Rows 2 90 94 := block c_2_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_0 : PLift (many 3 0 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_0 : Rows 3 0 2 := block c_3_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_3_0 : PLift (cut 3 3 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_3_1 : PLift (rest 3 3 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_3 : Rows 3 3 4 := single (bind c_3_3_0.down c_3_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_16_0 : PLift (cut 3 16 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_16_1 : PLift (rest 3 16 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_16 : Rows 3 16 17 := single (bind c_3_16_0.down c_3_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_21_0 : PLift (cut 3 21 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_21_1 : PLift (cut 3 21 16 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_21_2 : PLift (rest 3 21 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_21 : Rows 3 21 22 := single (bind c_3_21_0.down (bind c_3_21_1.down c_3_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_22_0 : PLift (cut 3 22 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_22_1 : PLift (cut 3 22 13 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_22_2 : PLift (cut 3 22 34 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_22_3 : PLift (rest 3 22 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_22 : Rows 3 22 23 := single (bind c_3_22_0.down (bind c_3_22_1.down (bind c_3_22_2.down c_3_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_62 : PLift (many 3 62 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_62 : Rows 3 62 63 := block c_3_62.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_64_0 : PLift (cut 3 64 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_64_1 : PLift (rest 3 64 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_64 : Rows 3 64 65 := single (bind c_3_64_0.down c_3_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_79 : PLift (many 3 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_79 : Rows 3 79 81 := block c_3_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_1 : PLift (many 4 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_1 : Rows 4 1 2 := block c_4_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_9_0 : PLift (cut 4 9 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_9_1 : PLift (rest 4 9 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_9 : Rows 4 9 10 := single (bind c_4_9_0.down c_4_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_28 : PLift (many 4 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_28 : Rows 4 28 29 := block c_4_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_44_0 : PLift (cut 4 44 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_44_1 : PLift (cut 4 44 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_44_2 : PLift (rest 4 44 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_44 : Rows 4 44 45 := single (bind c_4_44_0.down (bind c_4_44_1.down c_4_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_52 : PLift (many 4 52 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_52 : Rows 4 52 54 := block c_4_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_54 : PLift (many 4 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_54 : Rows 4 54 55 := block c_4_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_2_0 : PLift (cut 5 2 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_2_1 : PLift (rest 5 2 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_2 : Rows 5 2 3 := single (bind c_5_2_0.down c_5_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_4_0 : PLift (cut 5 4 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_4_1 : PLift (cut 5 4 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_4_2 : PLift (cut 5 4 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_4_3 : PLift (cut 5 4 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_4_4 : PLift (rest 5 4 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_4 : Rows 5 4 5 := single (bind c_5_4_0.down (bind c_5_4_1.down (bind c_5_4_2.down (bind c_5_4_3.down c_5_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_9 : PLift (many 5 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_9 : Rows 5 9 10 := block c_5_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_24_0 : PLift (cut 5 24 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_24_1 : PLift (rest 5 24 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_24 : Rows 5 24 25 := single (bind c_5_24_0.down c_5_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_28_0 : PLift (cut 5 28 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_28_1 : PLift (cut 5 28 19 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_28_2 : PLift (rest 5 28 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_28 : Rows 5 28 29 := single (bind c_5_28_0.down (bind c_5_28_1.down c_5_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_33 : PLift (many 5 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_33 : Rows 5 33 34 := block c_5_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_44_0 : PLift (cut 5 44 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_44_1 : PLift (cut 5 44 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_44_2 : PLift (cut 5 44 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_44_3 : PLift (rest 5 44 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_44 : Rows 5 44 45 := single (bind c_5_44_0.down (bind c_5_44_1.down (bind c_5_44_2.down c_5_44_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_54_0 : PLift (cut 5 54 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_54_1 : PLift (rest 5 54 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_54 : Rows 5 54 55 := single (bind c_5_54_0.down c_5_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_68_0 : PLift (cut 5 68 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_68_1 : PLift (cut 5 68 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_68_2 : PLift (cut 5 68 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_68_3 : PLift (cut 5 68 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_68_4 : PLift (cut 5 68 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_68_5 : PLift (cut 5 68 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_68_6 : PLift (rest 5 68 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_68 : Rows 5 68 69 := single (bind c_5_68_0.down (bind c_5_68_1.down (bind c_5_68_2.down (bind c_5_68_3.down (bind c_5_68_4.down (bind c_5_68_5.down c_5_68_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_2_0 : PLift (cut 6 2 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_2_1 : PLift (cut 6 2 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_2_2 : PLift (rest 6 2 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_2 : Rows 6 2 3 := single (bind c_6_2_0.down (bind c_6_2_1.down c_6_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_41 : PLift (many 6 41 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_41 : Rows 6 41 43 := block c_6_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_43 : PLift (many 6 43 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_43 : Rows 6 43 46 := block c_6_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_47 : PLift (many 6 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_47 : Rows 6 47 48 := block c_6_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_68 : PLift (many 7 68 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_68 : Rows 7 68 69 := block c_7_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_70 : PLift (many 7 70 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_70 : Rows 7 70 71 := block c_7_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_77_0 : PLift (cut 7 77 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_77_1 : PLift (cut 7 77 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_77_2 : PLift (cut 7 77 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_77_3 : PLift (rest 7 77 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_77 : Rows 7 77 78 := single (bind c_7_77_0.down (bind c_7_77_1.down (bind c_7_77_2.down c_7_77_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_80_0 : PLift (cut 7 80 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_80_1 : PLift (rest 7 80 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_80 : Rows 7 80 81 := single (bind c_7_80_0.down c_7_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_88_0 : PLift (cut 7 88 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_88_1 : PLift (cut 7 88 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_88_2 : PLift (rest 7 88 2 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_88 : Rows 7 88 89 := single (bind c_7_88_0.down (bind c_7_88_1.down c_7_88_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_0 : PLift (cut 8 2 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_1 : PLift (cut 8 2 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_2 : PLift (cut 8 2 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_3 : PLift (cut 8 2 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_4 : PLift (cut 8 2 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_5 : PLift (cut 8 2 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_6 : PLift (cut 8 2 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_7 : PLift (cut 8 2 25 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_2_8 : PLift (rest 8 2 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_2 : Rows 8 2 3 := single (bind c_8_2_0.down (bind c_8_2_1.down (bind c_8_2_2.down (bind c_8_2_3.down (bind c_8_2_4.down (bind c_8_2_5.down (bind c_8_2_6.down (bind c_8_2_7.down c_8_2_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_9_0 : PLift (cut 8 9 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_9_1 : PLift (cut 8 9 17 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_9_2 : PLift (rest 8 9 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_9 : Rows 8 9 10 := single (bind c_8_9_0.down (bind c_8_9_1.down c_8_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_39_0 : PLift (cut 8 39 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_39_1 : PLift (cut 8 39 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_39_2 : PLift (rest 8 39 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_39 : Rows 8 39 40 := single (bind c_8_39_0.down (bind c_8_39_1.down c_8_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_43_0 : PLift (cut 8 43 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_43_1 : PLift (rest 8 43 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_43 : Rows 8 43 44 := single (bind c_8_43_0.down c_8_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_51_0 : PLift (cut 8 51 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_51_1 : PLift (cut 8 51 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_51_2 : PLift (rest 8 51 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_51 : Rows 8 51 52 := single (bind c_8_51_0.down (bind c_8_51_1.down c_8_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_55_0 : PLift (cut 8 55 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_55_1 : PLift (cut 8 55 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_55_2 : PLift (rest 8 55 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_55 : Rows 8 55 56 := single (bind c_8_55_0.down (bind c_8_55_1.down c_8_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_64_0 : PLift (cut 8 64 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_64_1 : PLift (cut 8 64 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_8_64_2 : PLift (rest 8 64 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_8_64 : Rows 8 64 65 := single (bind c_8_64_0.down (bind c_8_64_1.down c_8_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_0 : PLift (cut 9 0 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_1 : PLift (cut 9 0 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_2 : PLift (cut 9 0 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_3 : PLift (cut 9 0 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_4 : PLift (cut 9 0 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_5 : PLift (cut 9 0 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_6 : PLift (cut 9 0 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_7 : PLift (cut 9 0 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_0_8 : PLift (rest 9 0 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_0 : Rows 9 0 1 := single (bind c_9_0_0.down (bind c_9_0_1.down (bind c_9_0_2.down (bind c_9_0_3.down (bind c_9_0_4.down (bind c_9_0_5.down (bind c_9_0_6.down (bind c_9_0_7.down c_9_0_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_19_0 : PLift (cut 9 19 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_19_1 : PLift (rest 9 19 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_19 : Rows 9 19 20 := single (bind c_9_19_0.down c_9_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_25_0 : PLift (cut 9 25 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_25_1 : PLift (cut 9 25 17 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_25_2 : PLift (rest 9 25 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_25 : Rows 9 25 26 := single (bind c_9_25_0.down (bind c_9_25_1.down c_9_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_38_0 : PLift (cut 9 38 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_38_1 : PLift (cut 9 38 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_38_2 : PLift (cut 9 38 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_38_3 : PLift (cut 9 38 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_38_4 : PLift (rest 9 38 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_38 : Rows 9 38 39 := single (bind c_9_38_0.down (bind c_9_38_1.down (bind c_9_38_2.down (bind c_9_38_3.down c_9_38_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_51 : PLift (many 9 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_51 : Rows 9 51 52 := block c_9_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_67_0 : PLift (cut 9 67 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_67_1 : PLift (rest 9 67 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_67 : Rows 9 67 68 := single (bind c_9_67_0.down c_9_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_92 : PLift (many 9 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_92 : Rows 9 92 93 := block c_9_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_21_0 : PLift (cut 10 21 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_21_1 : PLift (cut 10 21 25 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_21_2 : PLift (rest 10 21 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_21 : Rows 10 21 22 := single (bind c_10_21_0.down (bind c_10_21_1.down c_10_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_22 : PLift (many 10 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_22 : Rows 10 22 23 := block c_10_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_27_0 : PLift (cut 10 27 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_27_1 : PLift (cut 10 27 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_27_2 : PLift (cut 10 27 22 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_27_3 : PLift (rest 10 27 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_27 : Rows 10 27 28 := single (bind c_10_27_0.down (bind c_10_27_1.down (bind c_10_27_2.down c_10_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_37_0 : PLift (cut 10 37 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_37_1 : PLift (rest 10 37 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_37 : Rows 10 37 38 := single (bind c_10_37_0.down c_10_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_53_0 : PLift (cut 10 53 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_53_1 : PLift (rest 10 53 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_53 : Rows 10 53 54 := single (bind c_10_53_0.down c_10_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_54_0 : PLift (cut 10 54 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_54_1 : PLift (rest 10 54 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_54 : Rows 10 54 55 := single (bind c_10_54_0.down c_10_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_65_0 : PLift (cut 10 65 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_65_1 : PLift (cut 10 65 3 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_65_2 : PLift (cut 10 65 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_65_3 : PLift (cut 10 65 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_65_4 : PLift (rest 10 65 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_65 : Rows 10 65 66 := single (bind c_10_65_0.down (bind c_10_65_1.down (bind c_10_65_2.down (bind c_10_65_3.down c_10_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_105 : PLift (many 10 105 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_105 : Rows 10 105 140 := block c_10_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_28_0 : PLift (cut 11 28 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_28_1 : PLift (cut 11 28 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_28_2 : PLift (cut 11 28 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_28_3 : PLift (cut 11 28 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_28_4 : PLift (rest 11 28 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_28 : Rows 11 28 29 := single (bind c_11_28_0.down (bind c_11_28_1.down (bind c_11_28_2.down (bind c_11_28_3.down c_11_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_69 : PLift (many 11 69 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_69 : Rows 11 69 71 := block c_11_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_5_0 : PLift (cut 12 5 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_5_1 : PLift (rest 12 5 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_5 : Rows 12 5 6 := single (bind c_12_5_0.down c_12_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_9 : PLift (many 12 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_9 : Rows 12 9 10 := block c_12_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_14_0 : PLift (cut 12 14 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_14_1 : PLift (rest 12 14 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_14 : Rows 12 14 15 := single (bind c_12_14_0.down c_12_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_22_0 : PLift (cut 12 22 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_22_1 : PLift (rest 12 22 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_22 : Rows 12 22 23 := single (bind c_12_22_0.down c_12_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_26_0 : PLift (cut 12 26 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_26_1 : PLift (rest 12 26 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_26 : Rows 12 26 27 := single (bind c_12_26_0.down c_12_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_40_0 : PLift (cut 12 40 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_40_1 : PLift (rest 12 40 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_40 : Rows 12 40 41 := single (bind c_12_40_0.down c_12_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_45_0 : PLift (cut 12 45 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_45_1 : PLift (rest 12 45 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_45 : Rows 12 45 46 := single (bind c_12_45_0.down c_12_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_46_0 : PLift (cut 12 46 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_46_1 : PLift (rest 12 46 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_46 : Rows 12 46 47 := single (bind c_12_46_0.down c_12_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_87 : PLift (many 12 87 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_87 : Rows 12 87 88 := block c_12_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_2_0 : PLift (cut 13 2 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_2_1 : PLift (cut 13 2 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_2_2 : PLift (rest 13 2 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_2 : Rows 13 2 3 := single (bind c_13_2_0.down (bind c_13_2_1.down c_13_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_10_0 : PLift (cut 13 10 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_10_1 : PLift (rest 13 10 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_10 : Rows 13 10 11 := single (bind c_13_10_0.down c_13_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_17_0 : PLift (cut 13 17 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_17_1 : PLift (cut 13 17 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_17_2 : PLift (cut 13 17 19 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_17_3 : PLift (cut 13 17 30 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_17_4 : PLift (cut 13 17 32 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_17_5 : PLift (cut 13 17 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_17_6 : PLift (rest 13 17 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_17 : Rows 13 17 18 := single (bind c_13_17_0.down (bind c_13_17_1.down (bind c_13_17_2.down (bind c_13_17_3.down (bind c_13_17_4.down (bind c_13_17_5.down c_13_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_37_0 : PLift (cut 13 37 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_37_1 : PLift (cut 13 37 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_37_2 : PLift (cut 13 37 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_37_3 : PLift (cut 13 37 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_37_4 : PLift (rest 13 37 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_37 : Rows 13 37 38 := single (bind c_13_37_0.down (bind c_13_37_1.down (bind c_13_37_2.down (bind c_13_37_3.down c_13_37_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_44 : PLift (many 13 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_44 : Rows 13 44 45 := block c_13_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_48_0 : PLift (cut 13 48 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_48_1 : PLift (cut 13 48 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_48_2 : PLift (cut 13 48 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_48_3 : PLift (cut 13 48 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_48_4 : PLift (rest 13 48 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_48 : Rows 13 48 49 := single (bind c_13_48_0.down (bind c_13_48_1.down (bind c_13_48_2.down (bind c_13_48_3.down c_13_48_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_59 : PLift (many 13 59 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_59 : Rows 13 59 60 := block c_13_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_75 : PLift (many 13 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_75 : Rows 13 75 76 := block c_13_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_89 : PLift (many 13 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_89 : Rows 13 89 90 := block c_13_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_98 : PLift (many 13 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_98 : Rows 13 98 99 := block c_13_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_0 : PLift (cut 14 5 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_1 : PLift (cut 14 5 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_2 : PLift (cut 14 5 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_3 : PLift (cut 14 5 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_4 : PLift (cut 14 5 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_5 : PLift (cut 14 5 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_6 : PLift (cut 14 5 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_5_7 : PLift (rest 14 5 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_5 : Rows 14 5 6 := single (bind c_14_5_0.down (bind c_14_5_1.down (bind c_14_5_2.down (bind c_14_5_3.down (bind c_14_5_4.down (bind c_14_5_5.down (bind c_14_5_6.down c_14_5_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_9 : PLift (many 14 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_9 : Rows 14 9 10 := block c_14_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_0 : PLift (cut 14 20 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_1 : PLift (cut 14 20 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_2 : PLift (cut 14 20 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_3 : PLift (cut 14 20 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_4 : PLift (cut 14 20 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_5 : PLift (cut 14 20 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_6 : PLift (cut 14 20 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_7 : PLift (cut 14 20 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_8 : PLift (cut 14 20 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_20_9 : PLift (rest 14 20 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_20 : Rows 14 20 21 := single (bind c_14_20_0.down (bind c_14_20_1.down (bind c_14_20_2.down (bind c_14_20_3.down (bind c_14_20_4.down (bind c_14_20_5.down (bind c_14_20_6.down (bind c_14_20_7.down (bind c_14_20_8.down c_14_20_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_29_0 : PLift (cut 14 29 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_29_1 : PLift (cut 14 29 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_29_2 : PLift (cut 14 29 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_29_3 : PLift (cut 14 29 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_29_4 : PLift (cut 14 29 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_29_5 : PLift (cut 14 29 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_29_6 : PLift (rest 14 29 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_29 : Rows 14 29 30 := single (bind c_14_29_0.down (bind c_14_29_1.down (bind c_14_29_2.down (bind c_14_29_3.down (bind c_14_29_4.down (bind c_14_29_5.down c_14_29_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_35 : PLift (many 14 35 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_35 : Rows 14 35 39 := block c_14_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_95 : PLift (many 14 95 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_95 : Rows 14 95 97 := block c_14_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_7_0 : PLift (cut 16 7 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_7_1 : PLift (rest 16 7 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_7 : Rows 16 7 8 := single (bind c_16_7_0.down c_16_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_27_0 : PLift (cut 16 27 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_27_1 : PLift (cut 16 27 30 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_27_2 : PLift (rest 16 27 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_27 : Rows 16 27 28 := single (bind c_16_27_0.down (bind c_16_27_1.down c_16_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_62_0 : PLift (cut 16 62 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_62_1 : PLift (cut 16 62 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_62_2 : PLift (rest 16 62 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_62 : Rows 16 62 63 := single (bind c_16_62_0.down (bind c_16_62_1.down c_16_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_89_0 : PLift (cut 16 89 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_89_1 : PLift (rest 16 89 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_89 : Rows 16 89 90 := single (bind c_16_89_0.down c_16_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_0_0 : PLift (cut 17 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_0_1 : PLift (cut 17 0 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_0_2 : PLift (cut 17 0 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_0_3 : PLift (cut 17 0 26 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_0_4 : PLift (rest 17 0 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_0 : Rows 17 0 1 := single (bind c_17_0_0.down (bind c_17_0_1.down (bind c_17_0_2.down (bind c_17_0_3.down c_17_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_13_0 : PLift (cut 17 13 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_13_1 : PLift (rest 17 13 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_13 : Rows 17 13 14 := single (bind c_17_13_0.down c_17_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_17_0 : PLift (cut 17 17 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_17_1 : PLift (cut 17 17 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_17_2 : PLift (cut 17 17 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_17_3 : PLift (cut 17 17 18 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_17_4 : PLift (rest 17 17 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_17 : Rows 17 17 18 := single (bind c_17_17_0.down (bind c_17_17_1.down (bind c_17_17_2.down (bind c_17_17_3.down c_17_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_22_0 : PLift (cut 17 22 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_22_1 : PLift (cut 17 22 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_22_2 : PLift (cut 17 22 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_22_3 : PLift (rest 17 22 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_22 : Rows 17 22 23 := single (bind c_17_22_0.down (bind c_17_22_1.down (bind c_17_22_2.down c_17_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_31_0 : PLift (cut 17 31 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_31_1 : PLift (cut 17 31 23 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_31_2 : PLift (rest 17 31 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_31 : Rows 17 31 32 := single (bind c_17_31_0.down (bind c_17_31_1.down c_17_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_50_0 : PLift (cut 17 50 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_50_1 : PLift (cut 17 50 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_50_2 : PLift (cut 17 50 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_50_3 : PLift (cut 17 50 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_50_4 : PLift (rest 17 50 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_50 : Rows 17 50 51 := single (bind c_17_50_0.down (bind c_17_50_1.down (bind c_17_50_2.down (bind c_17_50_3.down c_17_50_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_65_0 : PLift (cut 17 65 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_65_1 : PLift (cut 17 65 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_65_2 : PLift (cut 17 65 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_65_3 : PLift (cut 17 65 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_65_4 : PLift (cut 17 65 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_65_5 : PLift (rest 17 65 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_65 : Rows 17 65 66 := single (bind c_17_65_0.down (bind c_17_65_1.down (bind c_17_65_2.down (bind c_17_65_3.down (bind c_17_65_4.down c_17_65_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_67_0 : PLift (cut 17 67 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_67_1 : PLift (cut 17 67 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_67_2 : PLift (cut 17 67 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_67_3 : PLift (cut 17 67 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_67_4 : PLift (cut 17 67 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_67_5 : PLift (rest 17 67 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_67 : Rows 17 67 68 := single (bind c_17_67_0.down (bind c_17_67_1.down (bind c_17_67_2.down (bind c_17_67_3.down (bind c_17_67_4.down c_17_67_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_87 : PLift (many 17 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_87 : Rows 17 87 89 := block c_17_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_92 : PLift (many 17 92 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_92 : Rows 17 92 96 := block c_17_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_108 : PLift (many 17 108 32 = true) := ⟨batched (by decide +kernel)⟩
theorem r_17_108 : Rows 17 108 140 := block c_17_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_14_0 : PLift (cut 18 14 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_14_1 : PLift (rest 18 14 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_14 : Rows 18 14 15 := single (bind c_18_14_0.down c_18_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_17_0 : PLift (cut 18 17 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_17_1 : PLift (cut 18 17 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_17_2 : PLift (cut 18 17 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_17_3 : PLift (cut 18 17 21 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_17_4 : PLift (cut 18 17 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_17_5 : PLift (rest 18 17 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_17 : Rows 18 17 18 := single (bind c_18_17_0.down (bind c_18_17_1.down (bind c_18_17_2.down (bind c_18_17_3.down (bind c_18_17_4.down c_18_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_43 : PLift (many 18 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_43 : Rows 18 43 44 := block c_18_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_56_0 : PLift (cut 18 56 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_56_1 : PLift (rest 18 56 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_56 : Rows 18 56 57 := single (bind c_18_56_0.down c_18_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_7 : PLift (many 19 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_7 : Rows 19 7 8 := block c_19_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_54 : PLift (many 19 54 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_54 : Rows 19 54 56 := block c_19_54.down

end KThree.SupportBatch3
