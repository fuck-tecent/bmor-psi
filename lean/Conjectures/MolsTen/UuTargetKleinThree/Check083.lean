import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_7 : PLift (many 94 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_7 : Rows 94 7 8 := block c_94_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_20_0 : PLift (cut 94 20 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_20_1 : PLift (cut 94 20 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_20_2 : PLift (cut 94 20 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_20_3 : PLift (cut 94 20 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_20_4 : PLift (cut 94 20 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_20_5 : PLift (rest 94 20 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_20 : Rows 94 20 21 := single (bind c_94_20_0.down (bind c_94_20_1.down (bind c_94_20_2.down (bind c_94_20_3.down (bind c_94_20_4.down c_94_20_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_22_0 : PLift (cut 94 22 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_22_1 : PLift (cut 94 22 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_22_2 : PLift (cut 94 22 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_22_3 : PLift (cut 94 22 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_22_4 : PLift (rest 94 22 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_22 : Rows 94 22 23 := single (bind c_94_22_0.down (bind c_94_22_1.down (bind c_94_22_2.down (bind c_94_22_3.down c_94_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_23_0 : PLift (cut 94 23 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_23_1 : PLift (rest 94 23 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_23 : Rows 94 23 24 := single (bind c_94_23_0.down c_94_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_24 : PLift (many 94 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_94_24 : Rows 94 24 25 := block c_94_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_48_0 : PLift (cut 94 48 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_48_1 : PLift (rest 94 48 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_48 : Rows 94 48 49 := single (bind c_94_48_0.down c_94_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_60_0 : PLift (cut 94 60 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_60_1 : PLift (cut 94 60 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_60_2 : PLift (cut 94 60 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_60_3 : PLift (rest 94 60 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_60 : Rows 94 60 61 := single (bind c_94_60_0.down (bind c_94_60_1.down (bind c_94_60_2.down c_94_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_62_0 : PLift (cut 94 62 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_62_1 : PLift (cut 94 62 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_62_2 : PLift (cut 94 62 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_62_3 : PLift (cut 94 62 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_62_4 : PLift (rest 94 62 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_62 : Rows 94 62 63 := single (bind c_94_62_0.down (bind c_94_62_1.down (bind c_94_62_2.down (bind c_94_62_3.down c_94_62_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_65_0 : PLift (cut 94 65 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_94_65_1 : PLift (rest 94 65 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_94_65 : Rows 94 65 66 := single (bind c_94_65_0.down c_94_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_11_0 : PLift (cut 95 11 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_11_1 : PLift (rest 95 11 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_11 : Rows 95 11 12 := single (bind c_95_11_0.down c_95_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_12_0 : PLift (cut 95 12 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_12_1 : PLift (rest 95 12 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_12 : Rows 95 12 13 := single (bind c_95_12_0.down c_95_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_22_0 : PLift (cut 95 22 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_22_1 : PLift (cut 95 22 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_22_2 : PLift (cut 95 22 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_22_3 : PLift (rest 95 22 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_22 : Rows 95 22 23 := single (bind c_95_22_0.down (bind c_95_22_1.down (bind c_95_22_2.down c_95_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_24 : PLift (many 95 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_95_24 : Rows 95 24 25 := block c_95_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_31_0 : PLift (cut 95 31 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_31_1 : PLift (cut 95 31 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_31_2 : PLift (cut 95 31 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_31_3 : PLift (cut 95 31 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_31_4 : PLift (rest 95 31 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_95_31 : Rows 95 31 32 := single (bind c_95_31_0.down (bind c_95_31_1.down (bind c_95_31_2.down (bind c_95_31_3.down c_95_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_95_48 : PLift (many 95 48 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_95_48 : Rows 95 48 51 := block c_95_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_96_9 : PLift (many 96 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_96_9 : Rows 96 9 10 := block c_96_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_20_0 : PLift (cut 97 20 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_20_1 : PLift (cut 97 20 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_20_2 : PLift (rest 97 20 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_20 : Rows 97 20 21 := single (bind c_97_20_0.down (bind c_97_20_1.down c_97_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_26_0 : PLift (cut 97 26 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_26_1 : PLift (cut 97 26 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_26_2 : PLift (cut 97 26 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_26_3 : PLift (cut 97 26 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_26_4 : PLift (cut 97 26 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_26_5 : PLift (rest 97 26 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_26 : Rows 97 26 27 := single (bind c_97_26_0.down (bind c_97_26_1.down (bind c_97_26_2.down (bind c_97_26_3.down (bind c_97_26_4.down c_97_26_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_32_0 : PLift (cut 97 32 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_32_1 : PLift (cut 97 32 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_32_2 : PLift (rest 97 32 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_32 : Rows 97 32 33 := single (bind c_97_32_0.down (bind c_97_32_1.down c_97_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_36 : PLift (many 97 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_36 : Rows 97 36 37 := block c_97_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_56 : PLift (many 97 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_97_56 : Rows 97 56 57 := block c_97_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_61_0 : PLift (cut 97 61 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_97_61_1 : PLift (rest 97 61 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_97_61 : Rows 97 61 62 := single (bind c_97_61_0.down c_97_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_11_0 : PLift (cut 98 11 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_11_1 : PLift (rest 98 11 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_11 : Rows 98 11 12 := single (bind c_98_11_0.down c_98_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_13_0 : PLift (cut 98 13 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_13_1 : PLift (cut 98 13 1 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_13_2 : PLift (cut 98 13 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_13_3 : PLift (cut 98 13 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_13_4 : PLift (cut 98 13 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_13_5 : PLift (cut 98 13 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_13_6 : PLift (rest 98 13 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_13 : Rows 98 13 14 := single (bind c_98_13_0.down (bind c_98_13_1.down (bind c_98_13_2.down (bind c_98_13_3.down (bind c_98_13_4.down (bind c_98_13_5.down c_98_13_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_17_0 : PLift (cut 98 17 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_17_1 : PLift (cut 98 17 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_17_2 : PLift (rest 98 17 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_98_17 : Rows 98 17 18 := single (bind c_98_17_0.down (bind c_98_17_1.down c_98_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_98_20 : PLift (many 98 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_98_20 : Rows 98 20 21 := block c_98_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_15_0 : PLift (cut 99 15 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_15_1 : PLift (rest 99 15 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_15 : Rows 99 15 16 := single (bind c_99_15_0.down c_99_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_0 : PLift (cut 99 17 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_1 : PLift (cut 99 17 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_2 : PLift (cut 99 17 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_3 : PLift (cut 99 17 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_4 : PLift (cut 99 17 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_5 : PLift (cut 99 17 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_6 : PLift (cut 99 17 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_7 : PLift (cut 99 17 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_8 : PLift (cut 99 17 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_17_9 : PLift (rest 99 17 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_17 : Rows 99 17 18 := single (bind c_99_17_0.down (bind c_99_17_1.down (bind c_99_17_2.down (bind c_99_17_3.down (bind c_99_17_4.down (bind c_99_17_5.down (bind c_99_17_6.down (bind c_99_17_7.down (bind c_99_17_8.down c_99_17_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_32_0 : PLift (cut 99 32 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_32_1 : PLift (cut 99 32 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_32_2 : PLift (cut 99 32 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_32_3 : PLift (cut 99 32 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_32_4 : PLift (rest 99 32 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_99_32 : Rows 99 32 33 := single (bind c_99_32_0.down (bind c_99_32_1.down (bind c_99_32_2.down (bind c_99_32_3.down c_99_32_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_99_48 : PLift (many 99 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_99_48 : Rows 99 48 49 := block c_99_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_7_0 : PLift (cut 100 7 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_7_1 : PLift (cut 100 7 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_7_2 : PLift (rest 100 7 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_7 : Rows 100 7 8 := single (bind c_100_7_0.down (bind c_100_7_1.down c_100_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_35 : PLift (many 100 35 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_35 : Rows 100 35 37 := block c_100_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_48 : PLift (many 100 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_48 : Rows 100 48 49 := block c_100_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_53 : PLift (many 100 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_100_53 : Rows 100 53 54 := block c_100_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_59_0 : PLift (cut 100 59 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_100_59_1 : PLift (rest 100 59 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_100_59 : Rows 100 59 60 := single (bind c_100_59_0.down c_100_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_3_0 : PLift (cut 101 3 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_3_1 : PLift (cut 101 3 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_3_2 : PLift (cut 101 3 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_3_3 : PLift (rest 101 3 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_3 : Rows 101 3 4 := single (bind c_101_3_0.down (bind c_101_3_1.down (bind c_101_3_2.down c_101_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_8_0 : PLift (cut 101 8 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_8_1 : PLift (cut 101 8 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_8_2 : PLift (cut 101 8 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_8_3 : PLift (rest 101 8 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_8 : Rows 101 8 9 := single (bind c_101_8_0.down (bind c_101_8_1.down (bind c_101_8_2.down c_101_8_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_23_0 : PLift (cut 101 23 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_101_23_1 : PLift (rest 101 23 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_101_23 : Rows 101 23 24 := single (bind c_101_23_0.down c_101_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_0_0 : PLift (cut 102 0 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_0_1 : PLift (rest 102 0 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_0 : Rows 102 0 1 := single (bind c_102_0_0.down c_102_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_2 : PLift (many 102 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_102_2 : Rows 102 2 3 := block c_102_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_5_0 : PLift (cut 102 5 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_5_1 : PLift (cut 102 5 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_5_2 : PLift (rest 102 5 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_5 : Rows 102 5 6 := single (bind c_102_5_0.down (bind c_102_5_1.down c_102_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_15_0 : PLift (cut 102 15 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_15_1 : PLift (rest 102 15 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_15 : Rows 102 15 16 := single (bind c_102_15_0.down c_102_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_23_0 : PLift (cut 102 23 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_23_1 : PLift (cut 102 23 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_23_2 : PLift (cut 102 23 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_23_3 : PLift (cut 102 23 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_23_4 : PLift (rest 102 23 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_23 : Rows 102 23 24 := single (bind c_102_23_0.down (bind c_102_23_1.down (bind c_102_23_2.down (bind c_102_23_3.down c_102_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_45_0 : PLift (cut 102 45 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_102_45_1 : PLift (rest 102 45 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_102_45 : Rows 102 45 46 := single (bind c_102_45_0.down c_102_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_3_0 : PLift (cut 103 3 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_3_1 : PLift (cut 103 3 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_3_2 : PLift (rest 103 3 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_3 : Rows 103 3 4 := single (bind c_103_3_0.down (bind c_103_3_1.down c_103_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_20_0 : PLift (cut 103 20 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_20_1 : PLift (rest 103 20 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_103_20 : Rows 103 20 21 := single (bind c_103_20_0.down c_103_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_103_28 : PLift (many 103 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_103_28 : Rows 103 28 29 := block c_103_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_19_0 : PLift (cut 104 19 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_19_1 : PLift (cut 104 19 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_19_2 : PLift (cut 104 19 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_19_3 : PLift (rest 104 19 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_19 : Rows 104 19 20 := single (bind c_104_19_0.down (bind c_104_19_1.down (bind c_104_19_2.down c_104_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_22_0 : PLift (cut 104 22 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_22_1 : PLift (rest 104 22 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_22 : Rows 104 22 23 := single (bind c_104_22_0.down c_104_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_39 : PLift (many 104 39 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_104_39 : Rows 104 39 42 := block c_104_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_47_0 : PLift (cut 104 47 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_104_47_1 : PLift (rest 104 47 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_104_47 : Rows 104 47 48 := single (bind c_104_47_0.down c_104_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_2_0 : PLift (cut 105 2 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_2_1 : PLift (rest 105 2 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_2 : Rows 105 2 3 := single (bind c_105_2_0.down c_105_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_16_0 : PLift (cut 105 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_16_1 : PLift (cut 105 16 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_16_2 : PLift (cut 105 16 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_16_3 : PLift (cut 105 16 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_16_4 : PLift (rest 105 16 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_16 : Rows 105 16 17 := single (bind c_105_16_0.down (bind c_105_16_1.down (bind c_105_16_2.down (bind c_105_16_3.down c_105_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_18_0 : PLift (cut 105 18 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_18_1 : PLift (cut 105 18 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_18_2 : PLift (cut 105 18 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_18_3 : PLift (cut 105 18 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_18_4 : PLift (cut 105 18 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_18_5 : PLift (rest 105 18 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_18 : Rows 105 18 19 := single (bind c_105_18_0.down (bind c_105_18_1.down (bind c_105_18_2.down (bind c_105_18_3.down (bind c_105_18_4.down c_105_18_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_44_0 : PLift (cut 105 44 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_105_44_1 : PLift (rest 105 44 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_105_44 : Rows 105 44 45 := single (bind c_105_44_0.down c_105_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_30 : PLift (many 106 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_106_30 : Rows 106 30 31 := block c_106_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_48_0 : PLift (cut 106 48 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_48_1 : PLift (cut 106 48 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_48_2 : PLift (cut 106 48 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_48_3 : PLift (cut 106 48 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_106_48_4 : PLift (rest 106 48 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_106_48 : Rows 106 48 49 := single (bind c_106_48_0.down (bind c_106_48_1.down (bind c_106_48_2.down (bind c_106_48_3.down c_106_48_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_21_0 : PLift (cut 107 21 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_21_1 : PLift (cut 107 21 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_21_2 : PLift (rest 107 21 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_107_21 : Rows 107 21 22 := single (bind c_107_21_0.down (bind c_107_21_1.down c_107_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_107_36 : PLift (many 107 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_107_36 : Rows 107 36 37 := block c_107_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_46_0 : PLift (cut 108 46 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_108_46_1 : PLift (rest 108 46 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_108_46 : Rows 108 46 47 := single (bind c_108_46_0.down c_108_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_1_0 : PLift (cut 109 1 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_1_1 : PLift (rest 109 1 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_1 : Rows 109 1 2 := single (bind c_109_1_0.down c_109_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_12_0 : PLift (cut 109 12 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_12_1 : PLift (rest 109 12 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_12 : Rows 109 12 13 := single (bind c_109_12_0.down c_109_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_13_0 : PLift (cut 109 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_13_1 : PLift (cut 109 13 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_13_2 : PLift (rest 109 13 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_13 : Rows 109 13 14 := single (bind c_109_13_0.down (bind c_109_13_1.down c_109_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_16_0 : PLift (cut 109 16 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_16_1 : PLift (cut 109 16 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_16_2 : PLift (cut 109 16 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_16_3 : PLift (rest 109 16 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_16 : Rows 109 16 17 := single (bind c_109_16_0.down (bind c_109_16_1.down (bind c_109_16_2.down c_109_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_43_0 : PLift (cut 109 43 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_43_1 : PLift (cut 109 43 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_43_2 : PLift (rest 109 43 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_109_43 : Rows 109 43 44 := single (bind c_109_43_0.down (bind c_109_43_1.down c_109_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_109_49 : PLift (many 109 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_109_49 : Rows 109 49 50 := block c_109_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_8_0 : PLift (cut 110 8 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_8_1 : PLift (cut 110 8 11 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_8_2 : PLift (rest 110 8 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_110_8 : Rows 110 8 9 := single (bind c_110_8_0.down (bind c_110_8_1.down c_110_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_37 : PLift (many 110 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_37 : Rows 110 37 38 := block c_110_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_110_58 : PLift (many 110 58 28 = true) := ⟨batched (by decide +kernel)⟩
theorem r_110_58 : Rows 110 58 86 := block c_110_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_5_0 : PLift (cut 111 5 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_5_1 : PLift (cut 111 5 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_5_2 : PLift (rest 111 5 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_5 : Rows 111 5 6 := single (bind c_111_5_0.down (bind c_111_5_1.down c_111_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_9_0 : PLift (cut 111 9 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_9_1 : PLift (rest 111 9 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_9 : Rows 111 9 10 := single (bind c_111_9_0.down c_111_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_30_0 : PLift (cut 111 30 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_30_1 : PLift (cut 111 30 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_30_2 : PLift (rest 111 30 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_30 : Rows 111 30 31 := single (bind c_111_30_0.down (bind c_111_30_1.down c_111_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_36 : PLift (many 111 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_111_36 : Rows 111 36 37 := block c_111_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_43_0 : PLift (cut 111 43 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_43_1 : PLift (cut 111 43 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_43_2 : PLift (cut 111 43 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_111_43_3 : PLift (rest 111 43 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_111_43 : Rows 111 43 44 := single (bind c_111_43_0.down (bind c_111_43_1.down (bind c_111_43_2.down c_111_43_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_1_0 : PLift (cut 112 1 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_1_1 : PLift (cut 112 1 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_1_2 : PLift (cut 112 1 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_1_3 : PLift (rest 112 1 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_1 : Rows 112 1 2 := single (bind c_112_1_0.down (bind c_112_1_1.down (bind c_112_1_2.down c_112_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_12_0 : PLift (cut 112 12 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_12_1 : PLift (cut 112 12 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_12_2 : PLift (cut 112 12 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_12_3 : PLift (rest 112 12 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_12 : Rows 112 12 13 := single (bind c_112_12_0.down (bind c_112_12_1.down (bind c_112_12_2.down c_112_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_45_0 : PLift (cut 112 45 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_45_1 : PLift (cut 112 45 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_45_2 : PLift (rest 112 45 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_45 : Rows 112 45 46 := single (bind c_112_45_0.down (bind c_112_45_1.down c_112_45_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_51_0 : PLift (cut 112 51 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_51_1 : PLift (cut 112 51 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_112_51_2 : PLift (rest 112 51 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_112_51 : Rows 112 51 52 := single (bind c_112_51_0.down (bind c_112_51_1.down c_112_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_13_0 : PLift (cut 113 13 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_13_1 : PLift (cut 113 13 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_113_13_2 : PLift (rest 113 13 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_113_13 : Rows 113 13 14 := single (bind c_113_13_0.down (bind c_113_13_1.down c_113_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_3 : PLift (many 114 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_3 : Rows 114 3 4 := block c_114_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_7_0 : PLift (cut 114 7 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_7_1 : PLift (rest 114 7 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_7 : Rows 114 7 8 := single (bind c_114_7_0.down c_114_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_13 : PLift (many 114 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_13 : Rows 114 13 14 := block c_114_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_24 : PLift (many 114 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_114_24 : Rows 114 24 25 := block c_114_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_34_0 : PLift (cut 114 34 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_34_1 : PLift (rest 114 34 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_34 : Rows 114 34 35 := single (bind c_114_34_0.down c_114_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_48_0 : PLift (cut 114 48 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_48_1 : PLift (cut 114 48 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_48_2 : PLift (rest 114 48 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_48 : Rows 114 48 49 := single (bind c_114_48_0.down (bind c_114_48_1.down c_114_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_51_0 : PLift (cut 114 51 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_114_51_1 : PLift (rest 114 51 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_114_51 : Rows 114 51 52 := single (bind c_114_51_0.down c_114_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_2_0 : PLift (cut 115 2 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_2_1 : PLift (cut 115 2 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_2_2 : PLift (cut 115 2 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_2_3 : PLift (cut 115 2 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_2_4 : PLift (rest 115 2 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_2 : Rows 115 2 3 := single (bind c_115_2_0.down (bind c_115_2_1.down (bind c_115_2_2.down (bind c_115_2_3.down c_115_2_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_4 : PLift (many 115 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_115_4 : Rows 115 4 5 := block c_115_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_25_0 : PLift (cut 115 25 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_25_1 : PLift (cut 115 25 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_25_2 : PLift (cut 115 25 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_25_3 : PLift (cut 115 25 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_25_4 : PLift (cut 115 25 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_25_5 : PLift (cut 115 25 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_25_6 : PLift (rest 115 25 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_25 : Rows 115 25 26 := single (bind c_115_25_0.down (bind c_115_25_1.down (bind c_115_25_2.down (bind c_115_25_3.down (bind c_115_25_4.down (bind c_115_25_5.down c_115_25_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_26_0 : PLift (cut 115 26 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_26_1 : PLift (cut 115 26 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_26_2 : PLift (cut 115 26 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_26_3 : PLift (cut 115 26 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_26_4 : PLift (rest 115 26 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_26 : Rows 115 26 27 := single (bind c_115_26_0.down (bind c_115_26_1.down (bind c_115_26_2.down (bind c_115_26_3.down c_115_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_42_0 : PLift (cut 115 42 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_115_42_1 : PLift (rest 115 42 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_115_42 : Rows 115 42 43 := single (bind c_115_42_0.down c_115_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_116_56 : PLift (many 116 56 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_116_56 : Rows 116 56 58 := block c_116_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_17_0 : PLift (cut 117 17 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_17_1 : PLift (cut 117 17 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_17_2 : PLift (cut 117 17 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_17_3 : PLift (cut 117 17 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_17_4 : PLift (cut 117 17 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_17_5 : PLift (rest 117 17 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_17 : Rows 117 17 18 := single (bind c_117_17_0.down (bind c_117_17_1.down (bind c_117_17_2.down (bind c_117_17_3.down (bind c_117_17_4.down c_117_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_33 : PLift (many 117 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_117_33 : Rows 117 33 34 := block c_117_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_61_0 : PLift (cut 117 61 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_61_1 : PLift (cut 117 61 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_117_61_2 : PLift (rest 117 61 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_117_61 : Rows 117 61 62 := single (bind c_117_61_0.down (bind c_117_61_1.down c_117_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_3 : PLift (many 118 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_118_3 : Rows 118 3 4 := block c_118_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_6_0 : PLift (cut 118 6 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_6_1 : PLift (cut 118 6 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_6_2 : PLift (rest 118 6 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_6 : Rows 118 6 7 := single (bind c_118_6_0.down (bind c_118_6_1.down c_118_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_15_0 : PLift (cut 118 15 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_15_1 : PLift (cut 118 15 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_15_2 : PLift (cut 118 15 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_15_3 : PLift (cut 118 15 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_15_4 : PLift (cut 118 15 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_15_5 : PLift (cut 118 15 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_15_6 : PLift (rest 118 15 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_15 : Rows 118 15 16 := single (bind c_118_15_0.down (bind c_118_15_1.down (bind c_118_15_2.down (bind c_118_15_3.down (bind c_118_15_4.down (bind c_118_15_5.down c_118_15_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_17_0 : PLift (cut 118 17 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_17_1 : PLift (cut 118 17 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_17_2 : PLift (rest 118 17 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_17 : Rows 118 17 18 := single (bind c_118_17_0.down (bind c_118_17_1.down c_118_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_26_0 : PLift (cut 118 26 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_26_1 : PLift (cut 118 26 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_26_2 : PLift (cut 118 26 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_26_3 : PLift (rest 118 26 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_26 : Rows 118 26 27 := single (bind c_118_26_0.down (bind c_118_26_1.down (bind c_118_26_2.down c_118_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_46 : PLift (many 118 46 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_118_46 : Rows 118 46 50 := block c_118_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_50_0 : PLift (cut 118 50 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_118_50_1 : PLift (rest 118 50 1 = true) := ⟨completed (by decide +kernel)⟩
theorem r_118_50 : Rows 118 50 51 := single (bind c_118_50_0.down c_118_50_1.down)

end KThree.SupportBatch3
