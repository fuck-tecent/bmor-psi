import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_1_0 : PLift (cut 0 1 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_1_1 : PLift (rest 0 1 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_1 : Rows 0 1 2 := single (bind c_0_1_0.down c_0_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_6_0 : PLift (cut 0 6 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_6_1 : PLift (cut 0 6 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_6_2 : PLift (cut 0 6 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_6_3 : PLift (cut 0 6 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_6_4 : PLift (rest 0 6 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_6 : Rows 0 6 7 := single (bind c_0_6_0.down (bind c_0_6_1.down (bind c_0_6_2.down (bind c_0_6_3.down c_0_6_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_17_0 : PLift (cut 0 17 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_17_1 : PLift (cut 0 17 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_0_17_2 : PLift (rest 0 17 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_0_17 : Rows 0 17 18 := single (bind c_0_17_0.down (bind c_0_17_1.down c_0_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_10_0 : PLift (cut 1 10 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_10_1 : PLift (rest 1 10 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_10 : Rows 1 10 11 := single (bind c_1_10_0.down c_1_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_11_0 : PLift (cut 1 11 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_11_1 : PLift (cut 1 11 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_11_2 : PLift (cut 1 11 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_11_3 : PLift (rest 1 11 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_11 : Rows 1 11 12 := single (bind c_1_11_0.down (bind c_1_11_1.down (bind c_1_11_2.down c_1_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_25_0 : PLift (cut 1 25 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_25_1 : PLift (rest 1 25 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_25 : Rows 1 25 26 := single (bind c_1_25_0.down c_1_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_58_0 : PLift (cut 1 58 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_58_1 : PLift (rest 1 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_58 : Rows 1 58 59 := single (bind c_1_58_0.down c_1_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_63 : PLift (many 1 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_63 : Rows 1 63 64 := block c_1_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_64_0 : PLift (cut 1 64 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_64_1 : PLift (cut 1 64 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_64_2 : PLift (cut 1 64 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_64_3 : PLift (rest 1 64 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_1_64 : Rows 1 64 65 := single (bind c_1_64_0.down (bind c_1_64_1.down (bind c_1_64_2.down c_1_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_1_94 : PLift (many 1 94 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_1_94 : Rows 1 94 96 := block c_1_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_8 : PLift (many 2 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_8 : Rows 2 8 9 := block c_2_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_30_0 : PLift (cut 2 30 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_30_1 : PLift (rest 2 30 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_30 : Rows 2 30 31 := single (bind c_2_30_0.down c_2_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_32 : PLift (many 2 32 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_32 : Rows 2 32 34 := block c_2_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_47_0 : PLift (cut 2 47 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_47_1 : PLift (rest 2 47 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_47 : Rows 2 47 48 := single (bind c_2_47_0.down c_2_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_50 : PLift (many 2 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_2_50 : Rows 2 50 51 := block c_2_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_52_0 : PLift (cut 2 52 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_52_1 : PLift (cut 2 52 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_52_2 : PLift (rest 2 52 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_52 : Rows 2 52 53 := single (bind c_2_52_0.down (bind c_2_52_1.down c_2_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_53_0 : PLift (cut 2 53 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_53_1 : PLift (rest 2 53 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_53 : Rows 2 53 54 := single (bind c_2_53_0.down c_2_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_65_0 : PLift (cut 2 65 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_2_65_1 : PLift (rest 2 65 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_2_65 : Rows 2 65 66 := single (bind c_2_65_0.down c_2_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_4_0 : PLift (cut 3 4 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_4_1 : PLift (cut 3 4 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_4_2 : PLift (rest 3 4 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_3_4 : Rows 3 4 5 := single (bind c_3_4_0.down (bind c_3_4_1.down c_3_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_39 : PLift (many 3 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_39 : Rows 3 39 40 := block c_3_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_50 : PLift (many 3 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_50 : Rows 3 50 51 := block c_3_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_3_63 : PLift (many 3 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_3_63 : Rows 3 63 64 := block c_3_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_18_0 : PLift (cut 4 18 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_18_1 : PLift (cut 4 18 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_18_2 : PLift (rest 4 18 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_18 : Rows 4 18 19 := single (bind c_4_18_0.down (bind c_4_18_1.down c_4_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_19 : PLift (many 4 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_19 : Rows 4 19 20 := block c_4_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_20_0 : PLift (cut 4 20 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_20_1 : PLift (cut 4 20 18 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_20_2 : PLift (rest 4 20 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_20 : Rows 4 20 21 := single (bind c_4_20_0.down (bind c_4_20_1.down c_4_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_47_0 : PLift (cut 4 47 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_47_1 : PLift (cut 4 47 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_47_2 : PLift (rest 4 47 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_4_47 : Rows 4 47 48 := single (bind c_4_47_0.down (bind c_4_47_1.down c_4_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_51 : PLift (many 4 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_51 : Rows 4 51 52 := block c_4_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_55 : PLift (many 4 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_55 : Rows 4 55 56 := block c_4_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_4_93 : PLift (many 4 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_4_93 : Rows 4 93 94 := block c_4_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_5_0 : PLift (cut 5 5 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_5_1 : PLift (rest 5 5 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_5 : Rows 5 5 6 := single (bind c_5_5_0.down c_5_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_10_0 : PLift (cut 5 10 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_10_1 : PLift (cut 5 10 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_10_2 : PLift (cut 5 10 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_10_3 : PLift (cut 5 10 25 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_10_4 : PLift (rest 5 10 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_10 : Rows 5 10 11 := single (bind c_5_10_0.down (bind c_5_10_1.down (bind c_5_10_2.down (bind c_5_10_3.down c_5_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_17_0 : PLift (cut 5 17 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_17_1 : PLift (rest 5 17 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_17 : Rows 5 17 18 := single (bind c_5_17_0.down c_5_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_26_0 : PLift (cut 5 26 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_26_1 : PLift (cut 5 26 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_26_2 : PLift (cut 5 26 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_26_3 : PLift (cut 5 26 31 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_26_4 : PLift (rest 5 26 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_26 : Rows 5 26 27 := single (bind c_5_26_0.down (bind c_5_26_1.down (bind c_5_26_2.down (bind c_5_26_3.down c_5_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_32 : PLift (many 5 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_32 : Rows 5 32 33 := block c_5_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_50_0 : PLift (cut 5 50 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_50_1 : PLift (cut 5 50 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_50_2 : PLift (rest 5 50 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_50 : Rows 5 50 51 := single (bind c_5_50_0.down (bind c_5_50_1.down c_5_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_58 : PLift (many 5 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_58 : Rows 5 58 59 := block c_5_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_66_0 : PLift (cut 5 66 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_66_1 : PLift (rest 5 66 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_66 : Rows 5 66 67 := single (bind c_5_66_0.down c_5_66_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_69_0 : PLift (cut 5 69 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_69_1 : PLift (cut 5 69 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_69_2 : PLift (cut 5 69 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_69_3 : PLift (cut 5 69 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_69_4 : PLift (rest 5 69 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_5_69 : Rows 5 69 70 := single (bind c_5_69_0.down (bind c_5_69_1.down (bind c_5_69_2.down (bind c_5_69_3.down c_5_69_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_5_76 : PLift (many 5 76 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_5_76 : Rows 5 76 78 := block c_5_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_21 : PLift (many 6 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_21 : Rows 6 21 22 := block c_6_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_57_0 : PLift (cut 6 57 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_57_1 : PLift (rest 6 57 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_6_57 : Rows 6 57 58 := single (bind c_6_57_0.down c_6_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_6_89 : PLift (many 6 89 24 = true) := ⟨batched (by decide +kernel)⟩
theorem r_6_89 : Rows 6 89 113 := block c_6_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_8_0 : PLift (cut 7 8 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_8_1 : PLift (rest 7 8 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_8 : Rows 7 8 9 := single (bind c_7_8_0.down c_7_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_31_0 : PLift (cut 7 31 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_31_1 : PLift (cut 7 31 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_31_2 : PLift (cut 7 31 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_31_3 : PLift (cut 7 31 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_31_4 : PLift (cut 7 31 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_31_5 : PLift (rest 7 31 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_31 : Rows 7 31 32 := single (bind c_7_31_0.down (bind c_7_31_1.down (bind c_7_31_2.down (bind c_7_31_3.down (bind c_7_31_4.down c_7_31_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_42 : PLift (many 7 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_7_42 : Rows 7 42 43 := block c_7_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_50_0 : PLift (cut 7 50 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_50_1 : PLift (cut 7 50 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_50_2 : PLift (cut 7 50 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_50_3 : PLift (cut 7 50 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_50_4 : PLift (cut 7 50 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_50_5 : PLift (cut 7 50 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_50_6 : PLift (rest 7 50 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_50 : Rows 7 50 51 := single (bind c_7_50_0.down (bind c_7_50_1.down (bind c_7_50_2.down (bind c_7_50_3.down (bind c_7_50_4.down (bind c_7_50_5.down c_7_50_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_0 : PLift (cut 7 62 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_1 : PLift (cut 7 62 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_2 : PLift (cut 7 62 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_3 : PLift (cut 7 62 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_4 : PLift (cut 7 62 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_5 : PLift (cut 7 62 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_6 : PLift (cut 7 62 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_7 : PLift (cut 7 62 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_8 : PLift (cut 7 62 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_62_9 : PLift (rest 7 62 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_62 : Rows 7 62 63 := single (bind c_7_62_0.down (bind c_7_62_1.down (bind c_7_62_2.down (bind c_7_62_3.down (bind c_7_62_4.down (bind c_7_62_5.down (bind c_7_62_6.down (bind c_7_62_7.down (bind c_7_62_8.down c_7_62_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_83_0 : PLift (cut 7 83 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_7_83_1 : PLift (rest 7 83 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_7_83 : Rows 7 83 84 := single (bind c_7_83_0.down c_7_83_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_36_0 : PLift (cut 9 36 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_36_1 : PLift (rest 9 36 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_36 : Rows 9 36 37 := single (bind c_9_36_0.down c_9_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_41_0 : PLift (cut 9 41 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_41_1 : PLift (rest 9 41 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_9_41 : Rows 9 41 42 := single (bind c_9_41_0.down c_9_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_74 : PLift (many 9 74 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_74 : Rows 9 74 76 := block c_9_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_86 : PLift (many 9 86 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_86 : Rows 9 86 88 := block c_9_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_89 : PLift (many 9 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_89 : Rows 9 89 90 := block c_9_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_9_93 : PLift (many 9 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_9_93 : Rows 9 93 94 := block c_9_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_11 : PLift (many 10 11 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_11 : Rows 10 11 13 := block c_10_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_23_0 : PLift (cut 10 23 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_23_1 : PLift (rest 10 23 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_23 : Rows 10 23 24 := single (bind c_10_23_0.down c_10_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_32_0 : PLift (cut 10 32 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_32_1 : PLift (cut 10 32 2 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_32_2 : PLift (cut 10 32 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_32_3 : PLift (cut 10 32 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_32_4 : PLift (rest 10 32 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_32 : Rows 10 32 33 := single (bind c_10_32_0.down (bind c_10_32_1.down (bind c_10_32_2.down (bind c_10_32_3.down c_10_32_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_47_0 : PLift (cut 10 47 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_47_1 : PLift (rest 10 47 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_47 : Rows 10 47 48 := single (bind c_10_47_0.down c_10_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_49_0 : PLift (cut 10 49 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_49_1 : PLift (cut 10 49 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_49_2 : PLift (rest 10 49 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_49 : Rows 10 49 50 := single (bind c_10_49_0.down (bind c_10_49_1.down c_10_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_68_0 : PLift (cut 10 68 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_68_1 : PLift (cut 10 68 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_68_2 : PLift (cut 10 68 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_68_3 : PLift (rest 10 68 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_68 : Rows 10 68 69 := single (bind c_10_68_0.down (bind c_10_68_1.down (bind c_10_68_2.down c_10_68_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_86 : PLift (many 10 86 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_86 : Rows 10 86 87 := block c_10_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_93 : PLift (many 10 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_10_93 : Rows 10 93 94 := block c_10_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_102_0 : PLift (cut 10 102 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_102_1 : PLift (cut 10 102 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_10_102_2 : PLift (rest 10 102 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_10_102 : Rows 10 102 103 := single (bind c_10_102_0.down (bind c_10_102_1.down c_10_102_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_30_0 : PLift (cut 11 30 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_30_1 : PLift (rest 11 30 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_30 : Rows 11 30 31 := single (bind c_11_30_0.down c_11_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_37 : PLift (many 11 37 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_37 : Rows 11 37 39 := block c_11_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_49_0 : PLift (cut 11 49 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_49_1 : PLift (cut 11 49 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_49_2 : PLift (rest 11 49 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_11_49 : Rows 11 49 50 := single (bind c_11_49_0.down (bind c_11_49_1.down c_11_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_50 : PLift (many 11 50 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_50 : Rows 11 50 54 := block c_11_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_66 : PLift (many 11 66 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_66 : Rows 11 66 68 := block c_11_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_11_71 : PLift (many 11 71 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_11_71 : Rows 11 71 72 := block c_11_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_15_0 : PLift (cut 12 15 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_15_1 : PLift (cut 12 15 17 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_15_2 : PLift (rest 12 15 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_15 : Rows 12 15 16 := single (bind c_12_15_0.down (bind c_12_15_1.down c_12_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_16_0 : PLift (cut 12 16 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_16_1 : PLift (rest 12 16 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_16 : Rows 12 16 17 := single (bind c_12_16_0.down c_12_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_24 : PLift (many 12 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_24 : Rows 12 24 25 := block c_12_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_42_0 : PLift (cut 12 42 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_42_1 : PLift (cut 12 42 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_42_2 : PLift (cut 12 42 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_42_3 : PLift (cut 12 42 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_42_4 : PLift (rest 12 42 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_42 : Rows 12 42 43 := single (bind c_12_42_0.down (bind c_12_42_1.down (bind c_12_42_2.down (bind c_12_42_3.down c_12_42_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_78_0 : PLift (cut 12 78 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_78_1 : PLift (rest 12 78 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_78 : Rows 12 78 79 := single (bind c_12_78_0.down c_12_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_79 : PLift (many 12 79 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_79 : Rows 12 79 82 := block c_12_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_90 : PLift (many 12 90 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_12_90 : Rows 12 90 93 := block c_12_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_103_0 : PLift (cut 12 103 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_12_103_1 : PLift (rest 12 103 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_12_103 : Rows 12 103 104 := single (bind c_12_103_0.down c_12_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_24_0 : PLift (cut 13 24 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_24_1 : PLift (cut 13 24 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_24_2 : PLift (cut 13 24 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_24_3 : PLift (cut 13 24 19 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_24_4 : PLift (rest 13 24 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_24 : Rows 13 24 25 := single (bind c_13_24_0.down (bind c_13_24_1.down (bind c_13_24_2.down (bind c_13_24_3.down c_13_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_28_0 : PLift (cut 13 28 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_28_1 : PLift (cut 13 28 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_28_2 : PLift (cut 13 28 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_28_3 : PLift (cut 13 28 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_28_4 : PLift (cut 13 28 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_28_5 : PLift (cut 13 28 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_28_6 : PLift (rest 13 28 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_28 : Rows 13 28 29 := single (bind c_13_28_0.down (bind c_13_28_1.down (bind c_13_28_2.down (bind c_13_28_3.down (bind c_13_28_4.down (bind c_13_28_5.down c_13_28_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_32_0 : PLift (cut 13 32 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_32_1 : PLift (rest 13 32 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_32 : Rows 13 32 33 := single (bind c_13_32_0.down c_13_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_39_0 : PLift (cut 13 39 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_39_1 : PLift (cut 13 39 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_39_2 : PLift (cut 13 39 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_39_3 : PLift (rest 13 39 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_39 : Rows 13 39 40 := single (bind c_13_39_0.down (bind c_13_39_1.down (bind c_13_39_2.down c_13_39_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_42 : PLift (many 13 42 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_13_42 : Rows 13 42 44 := block c_13_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_0 : PLift (cut 13 62 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_1 : PLift (cut 13 62 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_2 : PLift (cut 13 62 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_3 : PLift (cut 13 62 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_4 : PLift (cut 13 62 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_5 : PLift (cut 13 62 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_6 : PLift (cut 13 62 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_7 : PLift (cut 13 62 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_62_8 : PLift (rest 13 62 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_62 : Rows 13 62 63 := single (bind c_13_62_0.down (bind c_13_62_1.down (bind c_13_62_2.down (bind c_13_62_3.down (bind c_13_62_4.down (bind c_13_62_5.down (bind c_13_62_6.down (bind c_13_62_7.down c_13_62_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_66_0 : PLift (cut 13 66 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_66_1 : PLift (cut 13 66 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_66_2 : PLift (cut 13 66 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_66_3 : PLift (rest 13 66 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_66 : Rows 13 66 67 := single (bind c_13_66_0.down (bind c_13_66_1.down (bind c_13_66_2.down c_13_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_91_0 : PLift (cut 13 91 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_13_91_1 : PLift (rest 13 91 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_13_91 : Rows 13 91 92 := single (bind c_13_91_0.down c_13_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_4_0 : PLift (cut 14 4 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_4_1 : PLift (cut 14 4 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_4_2 : PLift (cut 14 4 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_4_3 : PLift (cut 14 4 17 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_4_4 : PLift (rest 14 4 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_4 : Rows 14 4 5 := single (bind c_14_4_0.down (bind c_14_4_1.down (bind c_14_4_2.down (bind c_14_4_3.down c_14_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_19 : PLift (many 14 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_19 : Rows 14 19 20 := block c_14_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_28 : PLift (many 14 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_14_28 : Rows 14 28 29 := block c_14_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_45_0 : PLift (cut 14 45 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_45_1 : PLift (rest 14 45 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_45 : Rows 14 45 46 := single (bind c_14_45_0.down c_14_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_84_0 : PLift (cut 14 84 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_84_1 : PLift (cut 14 84 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_14_84_2 : PLift (rest 14 84 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_14_84 : Rows 14 84 85 := single (bind c_14_84_0.down (bind c_14_84_1.down c_14_84_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_3_0 : PLift (cut 15 3 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_3_1 : PLift (cut 15 3 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_3_2 : PLift (rest 15 3 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_3 : Rows 15 3 4 := single (bind c_15_3_0.down (bind c_15_3_1.down c_15_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_4 : PLift (many 15 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_15_4 : Rows 15 4 5 := block c_15_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_18_0 : PLift (cut 15 18 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_18_1 : PLift (cut 15 18 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_18_2 : PLift (cut 15 18 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_18_3 : PLift (cut 15 18 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_18_4 : PLift (rest 15 18 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_18 : Rows 15 18 19 := single (bind c_15_18_0.down (bind c_15_18_1.down (bind c_15_18_2.down (bind c_15_18_3.down c_15_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_31_0 : PLift (cut 15 31 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_31_1 : PLift (cut 15 31 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_31_2 : PLift (cut 15 31 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_31_3 : PLift (cut 15 31 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_31_4 : PLift (cut 15 31 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_31_5 : PLift (rest 15 31 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_31 : Rows 15 31 32 := single (bind c_15_31_0.down (bind c_15_31_1.down (bind c_15_31_2.down (bind c_15_31_3.down (bind c_15_31_4.down c_15_31_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_0 : PLift (cut 15 33 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_1 : PLift (cut 15 33 1 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_2 : PLift (cut 15 33 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_3 : PLift (cut 15 33 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_4 : PLift (cut 15 33 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_5 : PLift (cut 15 33 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_6 : PLift (cut 15 33 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_7 : PLift (cut 15 33 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_8 : PLift (cut 15 33 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_33_9 : PLift (rest 15 33 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_33 : Rows 15 33 34 := single (bind c_15_33_0.down (bind c_15_33_1.down (bind c_15_33_2.down (bind c_15_33_3.down (bind c_15_33_4.down (bind c_15_33_5.down (bind c_15_33_6.down (bind c_15_33_7.down (bind c_15_33_8.down c_15_33_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_44_0 : PLift (cut 15 44 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_44_1 : PLift (cut 15 44 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_15_44_2 : PLift (rest 15 44 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_15_44 : Rows 15 44 45 := single (bind c_15_44_0.down (bind c_15_44_1.down c_15_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_11_0 : PLift (cut 16 11 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_11_1 : PLift (cut 16 11 2 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_11_2 : PLift (rest 16 11 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_11 : Rows 16 11 12 := single (bind c_16_11_0.down (bind c_16_11_1.down c_16_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_21 : PLift (many 16 21 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_21 : Rows 16 21 23 := block c_16_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_40 : PLift (many 16 40 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_40 : Rows 16 40 42 := block c_16_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_74_0 : PLift (cut 16 74 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_74_1 : PLift (rest 16 74 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_16_74 : Rows 16 74 75 := single (bind c_16_74_0.down c_16_74_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_78 : PLift (many 16 78 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_78 : Rows 16 78 81 := block c_16_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_16_104 : PLift (many 16 104 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_16_104 : Rows 16 104 140 := block c_16_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_8_0 : PLift (cut 17 8 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_8_1 : PLift (cut 17 8 6 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_8_2 : PLift (rest 17 8 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_8 : Rows 17 8 9 := single (bind c_17_8_0.down (bind c_17_8_1.down c_17_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_19_0 : PLift (cut 17 19 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_19_1 : PLift (cut 17 19 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_19_2 : PLift (rest 17 19 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_19 : Rows 17 19 20 := single (bind c_17_19_0.down (bind c_17_19_1.down c_17_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_21_0 : PLift (cut 17 21 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_21_1 : PLift (cut 17 21 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_21_2 : PLift (cut 17 21 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_21_3 : PLift (cut 17 21 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_21_4 : PLift (cut 17 21 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_21_5 : PLift (rest 17 21 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_21 : Rows 17 21 22 := single (bind c_17_21_0.down (bind c_17_21_1.down (bind c_17_21_2.down (bind c_17_21_3.down (bind c_17_21_4.down c_17_21_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_28_0 : PLift (cut 17 28 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_28_1 : PLift (rest 17 28 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_28 : Rows 17 28 29 := single (bind c_17_28_0.down c_17_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_0 : PLift (cut 17 61 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_1 : PLift (cut 17 61 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_2 : PLift (cut 17 61 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_3 : PLift (cut 17 61 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_4 : PLift (cut 17 61 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_5 : PLift (cut 17 61 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_6 : PLift (cut 17 61 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_61_7 : PLift (rest 17 61 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_61 : Rows 17 61 62 := single (bind c_17_61_0.down (bind c_17_61_1.down (bind c_17_61_2.down (bind c_17_61_3.down (bind c_17_61_4.down (bind c_17_61_5.down (bind c_17_61_6.down c_17_61_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_103_0 : PLift (cut 17 103 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_17_103_1 : PLift (rest 17 103 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_17_103 : Rows 17 103 104 := single (bind c_17_103_0.down c_17_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_6_0 : PLift (rest 18 6 0 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_6 : Rows 18 6 7 := single c_18_6_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_7_0 : PLift (cut 18 7 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_7_1 : PLift (cut 18 7 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_7_2 : PLift (cut 18 7 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_7_3 : PLift (cut 18 7 19 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_7_4 : PLift (rest 18 7 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_18_7 : Rows 18 7 8 := single (bind c_18_7_0.down (bind c_18_7_1.down (bind c_18_7_2.down (bind c_18_7_3.down c_18_7_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_26 : PLift (many 18 26 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_26 : Rows 18 26 28 := block c_18_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_18_59 : PLift (many 18 59 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_18_59 : Rows 18 59 64 := block c_18_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_17_0 : PLift (cut 19 17 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_17_1 : PLift (cut 19 17 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_17_2 : PLift (cut 19 17 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_17_3 : PLift (cut 19 17 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_17_4 : PLift (cut 19 17 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_17_5 : PLift (rest 19 17 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_19_17 : Rows 19 17 18 := single (bind c_19_17_0.down (bind c_19_17_1.down (bind c_19_17_2.down (bind c_19_17_3.down (bind c_19_17_4.down c_19_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_24 : PLift (many 19 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_24 : Rows 19 24 25 := block c_19_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_32 : PLift (many 19 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_32 : Rows 19 32 33 := block c_19_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_19_75 : PLift (many 19 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_19_75 : Rows 19 75 76 := block c_19_75.down

end KThree.SupportBatch3
