import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_3_0 : PLift (cut 94 3 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_3_1 : PLift (cut 94 3 4 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_3_2 : PLift (rest 94 3 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_3 : Rows 94 3 4 := single (bind c_94_3_0.down (bind c_94_3_1.down c_94_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_16_0 : PLift (cut 94 16 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_16_1 : PLift (rest 94 16 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_16 : Rows 94 16 17 := single (bind c_94_16_0.down c_94_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_38_0 : PLift (cut 94 38 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_38_1 : PLift (cut 94 38 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_38_2 : PLift (rest 94 38 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_38 : Rows 94 38 39 := single (bind c_94_38_0.down (bind c_94_38_1.down c_94_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_45 : PLift (many 94 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_45 : Rows 94 45 47 := block c_94_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_50_0 : PLift (cut 94 50 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_50_1 : PLift (cut 94 50 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_50_2 : PLift (rest 94 50 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_50 : Rows 94 50 51 := single (bind c_94_50_0.down (bind c_94_50_1.down c_94_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_53_0 : PLift (cut 94 53 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_53_1 : PLift (rest 94 53 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_53 : Rows 94 53 54 := single (bind c_94_53_0.down c_94_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_0_0 : PLift (cut 95 0 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_0_1 : PLift (rest 95 0 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_0 : Rows 95 0 1 := single (bind c_95_0_0.down c_95_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_9_0 : PLift (cut 95 9 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_9_1 : PLift (cut 95 9 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_9_2 : PLift (rest 95 9 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_9 : Rows 95 9 10 := single (bind c_95_9_0.down (bind c_95_9_1.down c_95_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_16_0 : PLift (cut 95 16 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_16_1 : PLift (rest 95 16 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_16 : Rows 95 16 17 := single (bind c_95_16_0.down c_95_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_17_0 : PLift (cut 95 17 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_17_1 : PLift (rest 95 17 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_17 : Rows 95 17 18 := single (bind c_95_17_0.down c_95_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_27_0 : PLift (cut 95 27 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_27_1 : PLift (cut 95 27 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_27_2 : PLift (rest 95 27 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_27 : Rows 95 27 28 := single (bind c_95_27_0.down (bind c_95_27_1.down c_95_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_55 : PLift (many 95 55 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_95_55 : Rows 95 55 58 := block c_95_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_59 : PLift (many 95 59 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_95_59 : Rows 95 59 60 := block c_95_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_4_0 : PLift (cut 96 4 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_4_1 : PLift (rest 96 4 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_4 : Rows 96 4 5 := single (bind c_96_4_0.down c_96_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_12_0 : PLift (cut 96 12 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_12_1 : PLift (cut 96 12 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_12_2 : PLift (cut 96 12 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_12_3 : PLift (rest 96 12 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_12 : Rows 96 12 13 := single (bind c_96_12_0.down (bind c_96_12_1.down (bind c_96_12_2.down c_96_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_20_0 : PLift (cut 96 20 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_20_1 : PLift (cut 96 20 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_20_2 : PLift (rest 96 20 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_20 : Rows 96 20 21 := single (bind c_96_20_0.down (bind c_96_20_1.down c_96_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_31_0 : PLift (cut 96 31 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_31_1 : PLift (cut 96 31 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_31_2 : PLift (rest 96 31 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_96_31 : Rows 96 31 32 := single (bind c_96_31_0.down (bind c_96_31_1.down c_96_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_47 : PLift (many 96 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_47 : Rows 96 47 48 := block c_96_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_3_0 : PLift (cut 97 3 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_3_1 : PLift (cut 97 3 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_3_2 : PLift (rest 97 3 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_3 : Rows 97 3 4 := single (bind c_97_3_0.down (bind c_97_3_1.down c_97_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_0 : PLift (cut 97 27 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_1 : PLift (cut 97 27 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_2 : PLift (cut 97 27 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_3 : PLift (cut 97 27 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_4 : PLift (cut 97 27 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_5 : PLift (cut 97 27 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_6 : PLift (cut 97 27 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_7 : PLift (cut 97 27 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_27_8 : PLift (rest 97 27 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_27 : Rows 97 27 28 := single (bind c_97_27_0.down (bind c_97_27_1.down (bind c_97_27_2.down (bind c_97_27_3.down (bind c_97_27_4.down (bind c_97_27_5.down (bind c_97_27_6.down (bind c_97_27_7.down c_97_27_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_46 : PLift (many 97 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_46 : Rows 97 46 47 := block c_97_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_57 : PLift (many 97 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_57 : Rows 97 57 58 := block c_97_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_6_0 : PLift (cut 98 6 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_6_1 : PLift (cut 98 6 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_6_2 : PLift (cut 98 6 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_6_3 : PLift (cut 98 6 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_6_4 : PLift (cut 98 6 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_6_5 : PLift (rest 98 6 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_6 : Rows 98 6 7 := single (bind c_98_6_0.down (bind c_98_6_1.down (bind c_98_6_2.down (bind c_98_6_3.down (bind c_98_6_4.down c_98_6_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_8_0 : PLift (cut 98 8 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_8_1 : PLift (cut 98 8 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_8_2 : PLift (cut 98 8 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_8_3 : PLift (cut 98 8 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_8_4 : PLift (rest 98 8 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_8 : Rows 98 8 9 := single (bind c_98_8_0.down (bind c_98_8_1.down (bind c_98_8_2.down (bind c_98_8_3.down c_98_8_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_4_0 : PLift (cut 99 4 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_4_1 : PLift (rest 99 4 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_4 : Rows 99 4 5 := single (bind c_99_4_0.down c_99_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_5_0 : PLift (cut 99 5 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_5_1 : PLift (cut 99 5 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_5_2 : PLift (rest 99 5 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_5 : Rows 99 5 6 := single (bind c_99_5_0.down (bind c_99_5_1.down c_99_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_7_0 : PLift (cut 99 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_7_1 : PLift (cut 99 7 5 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_7_2 : PLift (rest 99 7 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_7 : Rows 99 7 8 := single (bind c_99_7_0.down (bind c_99_7_1.down c_99_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_26_0 : PLift (cut 99 26 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_26_1 : PLift (cut 99 26 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_26_2 : PLift (cut 99 26 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_26_3 : PLift (cut 99 26 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_26_4 : PLift (cut 99 26 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_26_5 : PLift (rest 99 26 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_26 : Rows 99 26 27 := single (bind c_99_26_0.down (bind c_99_26_1.down (bind c_99_26_2.down (bind c_99_26_3.down (bind c_99_26_4.down c_99_26_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_31_0 : PLift (cut 99 31 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_31_1 : PLift (cut 99 31 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_31_2 : PLift (cut 99 31 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_31_3 : PLift (cut 99 31 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_31_4 : PLift (rest 99 31 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_31 : Rows 99 31 32 := single (bind c_99_31_0.down (bind c_99_31_1.down (bind c_99_31_2.down (bind c_99_31_3.down c_99_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_33_0 : PLift (cut 99 33 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_33_1 : PLift (cut 99 33 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_33_2 : PLift (cut 99 33 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_33_3 : PLift (rest 99 33 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_33 : Rows 99 33 34 := single (bind c_99_33_0.down (bind c_99_33_1.down (bind c_99_33_2.down c_99_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_39 : PLift (many 99 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_39 : Rows 99 39 40 := block c_99_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_60 : PLift (many 99 60 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_60 : Rows 99 60 61 := block c_99_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_1_0 : PLift (cut 100 1 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_1_1 : PLift (cut 100 1 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_1_2 : PLift (cut 100 1 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_1_3 : PLift (rest 100 1 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_1 : Rows 100 1 2 := single (bind c_100_1_0.down (bind c_100_1_1.down (bind c_100_1_2.down c_100_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_10_0 : PLift (cut 100 10 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_10_1 : PLift (rest 100 10 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_10 : Rows 100 10 11 := single (bind c_100_10_0.down c_100_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_17_0 : PLift (cut 100 17 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_17_1 : PLift (rest 100 17 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_17 : Rows 100 17 18 := single (bind c_100_17_0.down c_100_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_24_0 : PLift (cut 100 24 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_24_1 : PLift (cut 100 24 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_24_2 : PLift (rest 100 24 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_24 : Rows 100 24 25 := single (bind c_100_24_0.down (bind c_100_24_1.down c_100_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_31_0 : PLift (cut 100 31 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_31_1 : PLift (cut 100 31 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_31_2 : PLift (cut 100 31 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_31_3 : PLift (rest 100 31 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_31 : Rows 100 31 32 := single (bind c_100_31_0.down (bind c_100_31_1.down (bind c_100_31_2.down c_100_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_42 : PLift (many 100 42 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_42 : Rows 100 42 44 := block c_100_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_0 : PLift (many 101 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_101_0 : Rows 101 0 1 := block c_101_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_37 : PLift (many 101 37 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_101_37 : Rows 101 37 39 := block c_101_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_50 : PLift (many 101 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_101_50 : Rows 101 50 51 := block c_101_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_8_0 : PLift (cut 102 8 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_8_1 : PLift (rest 102 8 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_8 : Rows 102 8 9 := single (bind c_102_8_0.down c_102_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_28_0 : PLift (cut 102 28 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_28_1 : PLift (cut 102 28 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_28_2 : PLift (cut 102 28 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_28_3 : PLift (cut 102 28 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_28_4 : PLift (cut 102 28 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_28_5 : PLift (cut 102 28 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_28_6 : PLift (rest 102 28 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_28 : Rows 102 28 29 := single (bind c_102_28_0.down (bind c_102_28_1.down (bind c_102_28_2.down (bind c_102_28_3.down (bind c_102_28_4.down (bind c_102_28_5.down c_102_28_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_30 : PLift (many 102 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_102_30 : Rows 102 30 31 := block c_102_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_38 : PLift (many 102 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_102_38 : Rows 102 38 39 := block c_102_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_48 : PLift (many 102 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_102_48 : Rows 102 48 49 := block c_102_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_1_0 : PLift (cut 103 1 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_1_1 : PLift (cut 103 1 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_1_2 : PLift (cut 103 1 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_1_3 : PLift (cut 103 1 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_1_4 : PLift (rest 103 1 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_1 : Rows 103 1 2 := single (bind c_103_1_0.down (bind c_103_1_1.down (bind c_103_1_2.down (bind c_103_1_3.down c_103_1_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_15_0 : PLift (cut 103 15 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_15_1 : PLift (cut 103 15 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_15_2 : PLift (cut 103 15 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_15_3 : PLift (rest 103 15 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_15 : Rows 103 15 16 := single (bind c_103_15_0.down (bind c_103_15_1.down (bind c_103_15_2.down c_103_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_18_0 : PLift (cut 103 18 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_18_1 : PLift (cut 103 18 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_18_2 : PLift (rest 103 18 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_18 : Rows 103 18 19 := single (bind c_103_18_0.down (bind c_103_18_1.down c_103_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_25_0 : PLift (cut 103 25 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_25_1 : PLift (cut 103 25 3 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_25_2 : PLift (cut 103 25 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_25_3 : PLift (rest 103 25 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_25 : Rows 103 25 26 := single (bind c_103_25_0.down (bind c_103_25_1.down (bind c_103_25_2.down c_103_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_1_0 : PLift (cut 104 1 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_1_1 : PLift (rest 104 1 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_1 : Rows 104 1 2 := single (bind c_104_1_0.down c_104_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_8_0 : PLift (cut 104 8 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_8_1 : PLift (rest 104 8 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_8 : Rows 104 8 9 := single (bind c_104_8_0.down c_104_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_9 : PLift (many 104 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_9 : Rows 104 9 10 := block c_104_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_11_0 : PLift (cut 104 11 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_11_1 : PLift (cut 104 11 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_11_2 : PLift (cut 104 11 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_11_3 : PLift (rest 104 11 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_11 : Rows 104 11 12 := single (bind c_104_11_0.down (bind c_104_11_1.down (bind c_104_11_2.down c_104_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_16_0 : PLift (cut 104 16 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_16_1 : PLift (cut 104 16 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_16_2 : PLift (cut 104 16 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_16_3 : PLift (cut 104 16 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_16_4 : PLift (cut 104 16 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_16_5 : PLift (rest 104 16 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_16 : Rows 104 16 17 := single (bind c_104_16_0.down (bind c_104_16_1.down (bind c_104_16_2.down (bind c_104_16_3.down (bind c_104_16_4.down c_104_16_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_18_0 : PLift (cut 104 18 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_18_1 : PLift (cut 104 18 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_18_2 : PLift (cut 104 18 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_18_3 : PLift (cut 104 18 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_18_4 : PLift (rest 104 18 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_18 : Rows 104 18 19 := single (bind c_104_18_0.down (bind c_104_18_1.down (bind c_104_18_2.down (bind c_104_18_3.down c_104_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_53 : PLift (many 104 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_53 : Rows 104 53 54 := block c_104_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_38 : PLift (many 105 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_105_38 : Rows 105 38 39 := block c_105_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_42_0 : PLift (cut 105 42 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_42_1 : PLift (rest 105 42 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_42 : Rows 105 42 43 := single (bind c_105_42_0.down c_105_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_43_0 : PLift (cut 105 43 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_43_1 : PLift (cut 105 43 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_43_2 : PLift (rest 105 43 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_43 : Rows 105 43 44 := single (bind c_105_43_0.down (bind c_105_43_1.down c_105_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_54 : PLift (many 105 54 33 = true) := ⟨batched (by decide +kernel)⟩
theorem r_105_54 : Rows 105 54 87 := block c_105_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_0 : PLift (cut 106 24 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_1 : PLift (cut 106 24 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_2 : PLift (cut 106 24 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_3 : PLift (cut 106 24 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_4 : PLift (cut 106 24 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_5 : PLift (cut 106 24 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_6 : PLift (cut 106 24 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_24_7 : PLift (rest 106 24 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_24 : Rows 106 24 25 := single (bind c_106_24_0.down (bind c_106_24_1.down (bind c_106_24_2.down (bind c_106_24_3.down (bind c_106_24_4.down (bind c_106_24_5.down (bind c_106_24_6.down c_106_24_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_4_0 : PLift (cut 107 4 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_4_1 : PLift (cut 107 4 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_4_2 : PLift (cut 107 4 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_4_3 : PLift (rest 107 4 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_4 : Rows 107 4 5 := single (bind c_107_4_0.down (bind c_107_4_1.down (bind c_107_4_2.down c_107_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_6 : PLift (many 107 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_107_6 : Rows 107 6 7 := block c_107_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_17_0 : PLift (cut 107 17 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_17_1 : PLift (rest 107 17 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_17 : Rows 107 17 18 := single (bind c_107_17_0.down c_107_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_14_0 : PLift (cut 108 14 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_14_1 : PLift (rest 108 14 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_14 : Rows 108 14 15 := single (bind c_108_14_0.down c_108_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_22_0 : PLift (cut 108 22 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_22_1 : PLift (cut 108 22 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_22_2 : PLift (rest 108 22 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_22 : Rows 108 22 23 := single (bind c_108_22_0.down (bind c_108_22_1.down c_108_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_41 : PLift (many 108 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_41 : Rows 108 41 42 := block c_108_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_43 : PLift (many 108 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_108_43 : Rows 108 43 44 := block c_108_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_6_0 : PLift (cut 109 6 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_6_1 : PLift (rest 109 6 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_6 : Rows 109 6 7 := single (bind c_109_6_0.down c_109_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_12 : PLift (many 110 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_12 : Rows 110 12 13 := block c_110_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_17_0 : PLift (cut 110 17 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_17_1 : PLift (cut 110 17 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_17_2 : PLift (cut 110 17 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_17_3 : PLift (cut 110 17 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_17_4 : PLift (rest 110 17 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_17 : Rows 110 17 18 := single (bind c_110_17_0.down (bind c_110_17_1.down (bind c_110_17_2.down (bind c_110_17_3.down c_110_17_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_26_0 : PLift (cut 110 26 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_26_1 : PLift (cut 110 26 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_26_2 : PLift (cut 110 26 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_26_3 : PLift (cut 110 26 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_26_4 : PLift (cut 110 26 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_26_5 : PLift (rest 110 26 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_26 : Rows 110 26 27 := single (bind c_110_26_0.down (bind c_110_26_1.down (bind c_110_26_2.down (bind c_110_26_3.down (bind c_110_26_4.down c_110_26_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_28_0 : PLift (cut 110 28 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_28_1 : PLift (cut 110 28 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_28_2 : PLift (cut 110 28 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_28_3 : PLift (rest 110 28 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_28 : Rows 110 28 29 := single (bind c_110_28_0.down (bind c_110_28_1.down (bind c_110_28_2.down c_110_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_46 : PLift (many 110 46 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_46 : Rows 110 46 48 := block c_110_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_51_0 : PLift (cut 110 51 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_51_1 : PLift (rest 110 51 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_51 : Rows 110 51 52 := single (bind c_110_51_0.down c_110_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_52_0 : PLift (cut 110 52 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_52_1 : PLift (rest 110 52 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_52 : Rows 110 52 53 := single (bind c_110_52_0.down c_110_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_23_0 : PLift (cut 111 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_23_1 : PLift (cut 111 23 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_23_2 : PLift (rest 111 23 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_23 : Rows 111 23 24 := single (bind c_111_23_0.down (bind c_111_23_1.down c_111_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_24_0 : PLift (cut 111 24 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_24_1 : PLift (cut 111 24 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_24_2 : PLift (cut 111 24 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_24_3 : PLift (rest 111 24 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_24 : Rows 111 24 25 := single (bind c_111_24_0.down (bind c_111_24_1.down (bind c_111_24_2.down c_111_24_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_28 : PLift (many 111 28 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_28 : Rows 111 28 30 := block c_111_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_32_0 : PLift (cut 111 32 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_32_1 : PLift (rest 111 32 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_32 : Rows 111 32 33 := single (bind c_111_32_0.down c_111_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_44_0 : PLift (cut 111 44 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_44_1 : PLift (rest 111 44 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_44 : Rows 111 44 45 := single (bind c_111_44_0.down c_111_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_14_0 : PLift (cut 112 14 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_14_1 : PLift (cut 112 14 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_14_2 : PLift (cut 112 14 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_14_3 : PLift (rest 112 14 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_14 : Rows 112 14 15 := single (bind c_112_14_0.down (bind c_112_14_1.down (bind c_112_14_2.down c_112_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_19_0 : PLift (cut 112 19 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_19_1 : PLift (cut 112 19 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_19_2 : PLift (cut 112 19 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_19_3 : PLift (rest 112 19 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_19 : Rows 112 19 20 := single (bind c_112_19_0.down (bind c_112_19_1.down (bind c_112_19_2.down c_112_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_20_0 : PLift (cut 112 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_20_1 : PLift (cut 112 20 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_20_2 : PLift (cut 112 20 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_20_3 : PLift (rest 112 20 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_20 : Rows 112 20 21 := single (bind c_112_20_0.down (bind c_112_20_1.down (bind c_112_20_2.down c_112_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_24_0 : PLift (cut 112 24 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_24_1 : PLift (cut 112 24 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_24_2 : PLift (rest 112 24 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_24 : Rows 112 24 25 := single (bind c_112_24_0.down (bind c_112_24_1.down c_112_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_37_0 : PLift (cut 112 37 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_37_1 : PLift (rest 112 37 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_37 : Rows 112 37 38 := single (bind c_112_37_0.down c_112_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_0_0 : PLift (cut 113 0 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_0_1 : PLift (rest 113 0 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_0 : Rows 113 0 1 := single (bind c_113_0_0.down c_113_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_14_0 : PLift (cut 113 14 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_14_1 : PLift (rest 113 14 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_14 : Rows 113 14 15 := single (bind c_113_14_0.down c_113_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_19_0 : PLift (cut 113 19 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_19_1 : PLift (rest 113 19 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_19 : Rows 113 19 20 := single (bind c_113_19_0.down c_113_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_15_0 : PLift (cut 114 15 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_15_1 : PLift (cut 114 15 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_15_2 : PLift (cut 114 15 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_15_3 : PLift (cut 114 15 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_15_4 : PLift (cut 114 15 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_15_5 : PLift (cut 114 15 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_15_6 : PLift (rest 114 15 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_15 : Rows 114 15 16 := single (bind c_114_15_0.down (bind c_114_15_1.down (bind c_114_15_2.down (bind c_114_15_3.down (bind c_114_15_4.down (bind c_114_15_5.down c_114_15_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_32 : PLift (many 114 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_32 : Rows 114 32 33 := block c_114_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_53 : PLift (many 114 53 30 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_53 : Rows 114 53 83 := block c_114_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_14_0 : PLift (cut 115 14 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_14_1 : PLift (rest 115 14 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_14 : Rows 115 14 15 := single (bind c_115_14_0.down c_115_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_34 : PLift (many 115 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_115_34 : Rows 115 34 35 := block c_115_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_35_0 : PLift (cut 115 35 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_35_1 : PLift (rest 115 35 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_35 : Rows 115 35 36 := single (bind c_115_35_0.down c_115_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_55 : PLift (many 115 55 27 = true) := ⟨batched (by decide +kernel)⟩
theorem r_115_55 : Rows 115 55 82 := block c_115_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_26_0 : PLift (cut 116 26 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_26_1 : PLift (cut 116 26 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_26_2 : PLift (rest 116 26 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_116_26 : Rows 116 26 27 := single (bind c_116_26_0.down (bind c_116_26_1.down c_116_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_36 : PLift (many 116 36 7 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_36 : Rows 116 36 43 := block c_116_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_46 : PLift (many 116 46 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_46 : Rows 116 46 48 := block c_116_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_60 : PLift (many 116 60 43 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_60 : Rows 116 60 103 := block c_116_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_6_0 : PLift (cut 117 6 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_6_1 : PLift (cut 117 6 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_6_2 : PLift (rest 117 6 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_6 : Rows 117 6 7 := single (bind c_117_6_0.down (bind c_117_6_1.down c_117_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_16_0 : PLift (cut 117 16 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_16_1 : PLift (cut 117 16 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_16_2 : PLift (cut 117 16 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_16_3 : PLift (cut 117 16 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_16_4 : PLift (rest 117 16 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_16 : Rows 117 16 17 := single (bind c_117_16_0.down (bind c_117_16_1.down (bind c_117_16_2.down (bind c_117_16_3.down c_117_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_59_0 : PLift (cut 117 59 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_59_1 : PLift (cut 117 59 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_59_2 : PLift (rest 117 59 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_59 : Rows 117 59 60 := single (bind c_117_59_0.down (bind c_117_59_1.down c_117_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_63 : PLift (many 118 63 44 = true) := ⟨batched (by decide +kernel)⟩
theorem r_118_63 : Rows 118 63 107 := block c_118_63.down

end KThree.SupportBatch3
