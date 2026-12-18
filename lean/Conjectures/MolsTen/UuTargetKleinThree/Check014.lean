import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_2_0 : PLift (cut 20 2 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_2_1 : PLift (cut 20 2 7 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_2_2 : PLift (rest 20 2 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_2 : Rows 20 2 3 := single (bind c_20_2_0.down (bind c_20_2_1.down c_20_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_4 : PLift (many 20 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_4 : Rows 20 4 5 := block c_20_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_31_0 : PLift (cut 20 31 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_31_1 : PLift (rest 20 31 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_31 : Rows 20 31 32 := single (bind c_20_31_0.down c_20_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_46 : PLift (many 20 46 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_20_46 : Rows 20 46 48 := block c_20_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_49_0 : PLift (cut 20 49 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_49_1 : PLift (cut 20 49 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_20_49_2 : PLift (rest 20 49 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_20_49 : Rows 20 49 50 := single (bind c_20_49_0.down (bind c_20_49_1.down c_20_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_4_0 : PLift (cut 21 4 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_4_1 : PLift (rest 21 4 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_4 : Rows 21 4 5 := single (bind c_21_4_0.down c_21_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_37_0 : PLift (cut 21 37 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_37_1 : PLift (cut 21 37 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_37_2 : PLift (cut 21 37 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_37_3 : PLift (rest 21 37 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_37 : Rows 21 37 38 := single (bind c_21_37_0.down (bind c_21_37_1.down (bind c_21_37_2.down c_21_37_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_45 : PLift (many 21 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_45 : Rows 21 45 46 := block c_21_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_59_0 : PLift (cut 21 59 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_59_1 : PLift (rest 21 59 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_21_59 : Rows 21 59 60 := single (bind c_21_59_0.down c_21_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_21_71 : PLift (many 21 71 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_21_71 : Rows 21 71 73 := block c_21_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_0 : PLift (many 22 0 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_0 : Rows 22 0 3 := block c_22_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_6_0 : PLift (cut 22 6 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_6_1 : PLift (rest 22 6 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_6 : Rows 22 6 7 := single (bind c_22_6_0.down c_22_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_11_0 : PLift (cut 22 11 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_11_1 : PLift (rest 22 11 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_11 : Rows 22 11 12 := single (bind c_22_11_0.down c_22_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_12_0 : PLift (cut 22 12 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_12_1 : PLift (rest 22 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_12 : Rows 22 12 13 := single (bind c_22_12_0.down c_22_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_19_0 : PLift (cut 22 19 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_19_1 : PLift (cut 22 19 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_19_2 : PLift (rest 22 19 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_22_19 : Rows 22 19 20 := single (bind c_22_19_0.down (bind c_22_19_1.down c_22_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_22_76 : PLift (many 22 76 72 = true) := ⟨batched (by decide +kernel)⟩
theorem r_22_76 : Rows 22 76 148 := block c_22_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_0 : PLift (cut 23 7 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_1 : PLift (cut 23 7 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_2 : PLift (cut 23 7 5 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_3 : PLift (cut 23 7 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_4 : PLift (cut 23 7 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_5 : PLift (cut 23 7 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_6 : PLift (cut 23 7 27 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_7_7 : PLift (rest 23 7 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_7 : Rows 23 7 8 := single (bind c_23_7_0.down (bind c_23_7_1.down (bind c_23_7_2.down (bind c_23_7_3.down (bind c_23_7_4.down (bind c_23_7_5.down (bind c_23_7_6.down c_23_7_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_8_0 : PLift (cut 23 8 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_8_1 : PLift (rest 23 8 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_8 : Rows 23 8 9 := single (bind c_23_8_0.down c_23_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_16_0 : PLift (cut 23 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_16_1 : PLift (cut 23 16 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_16_2 : PLift (cut 23 16 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_16_3 : PLift (rest 23 16 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_16 : Rows 23 16 17 := single (bind c_23_16_0.down (bind c_23_16_1.down (bind c_23_16_2.down c_23_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_29_0 : PLift (cut 23 29 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_29_1 : PLift (cut 23 29 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_29_2 : PLift (rest 23 29 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_29 : Rows 23 29 30 := single (bind c_23_29_0.down (bind c_23_29_1.down c_23_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_38_0 : PLift (cut 23 38 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_38_1 : PLift (rest 23 38 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_38 : Rows 23 38 39 := single (bind c_23_38_0.down c_23_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_43 : PLift (many 23 43 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_23_43 : Rows 23 43 45 := block c_23_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_47_0 : PLift (cut 23 47 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_47_1 : PLift (cut 23 47 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_47_2 : PLift (rest 23 47 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_47 : Rows 23 47 48 := single (bind c_23_47_0.down (bind c_23_47_1.down c_23_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_51_0 : PLift (cut 23 51 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_23_51_1 : PLift (rest 23 51 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_23_51 : Rows 23 51 52 := single (bind c_23_51_0.down c_23_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_21_0 : PLift (cut 24 21 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_21_1 : PLift (rest 24 21 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_21 : Rows 24 21 22 := single (bind c_24_21_0.down c_24_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_26_0 : PLift (cut 24 26 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_26_1 : PLift (cut 24 26 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_26_2 : PLift (cut 24 26 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_26_3 : PLift (rest 24 26 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_26 : Rows 24 26 27 := single (bind c_24_26_0.down (bind c_24_26_1.down (bind c_24_26_2.down c_24_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_32_0 : PLift (cut 24 32 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_32_1 : PLift (cut 24 32 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_32_2 : PLift (cut 24 32 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_24_32_3 : PLift (rest 24 32 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_24_32 : Rows 24 32 33 := single (bind c_24_32_0.down (bind c_24_32_1.down (bind c_24_32_2.down c_24_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_9_0 : PLift (cut 25 9 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_9_1 : PLift (cut 25 9 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_9_2 : PLift (cut 25 9 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_9_3 : PLift (rest 25 9 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_9 : Rows 25 9 10 := single (bind c_25_9_0.down (bind c_25_9_1.down (bind c_25_9_2.down c_25_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_13_0 : PLift (cut 25 13 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_13_1 : PLift (cut 25 13 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_13_2 : PLift (cut 25 13 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_13_3 : PLift (cut 25 13 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_13_4 : PLift (cut 25 13 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_13_5 : PLift (cut 25 13 19 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_13_6 : PLift (rest 25 13 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_13 : Rows 25 13 14 := single (bind c_25_13_0.down (bind c_25_13_1.down (bind c_25_13_2.down (bind c_25_13_3.down (bind c_25_13_4.down (bind c_25_13_5.down c_25_13_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_40 : PLift (many 25 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_40 : Rows 25 40 41 := block c_25_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_63_0 : PLift (cut 25 63 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_63_1 : PLift (cut 25 63 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_63_2 : PLift (cut 25 63 15 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_63_3 : PLift (rest 25 63 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_25_63 : Rows 25 63 64 := single (bind c_25_63_0.down (bind c_25_63_1.down (bind c_25_63_2.down c_25_63_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_25_92 : PLift (many 25 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_25_92 : Rows 25 92 93 := block c_25_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_10_0 : PLift (cut 26 10 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_10_1 : PLift (cut 26 10 20 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_10_2 : PLift (rest 26 10 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_10 : Rows 26 10 11 := single (bind c_26_10_0.down (bind c_26_10_1.down c_26_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_17_0 : PLift (cut 26 17 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_17_1 : PLift (rest 26 17 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_17 : Rows 26 17 18 := single (bind c_26_17_0.down c_26_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_30_0 : PLift (cut 26 30 0 42 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_30_1 : PLift (rest 26 30 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_30 : Rows 26 30 31 := single (bind c_26_30_0.down c_26_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_50_0 : PLift (cut 26 50 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_50_1 : PLift (cut 26 50 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_50_2 : PLift (cut 26 50 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_50_3 : PLift (cut 26 50 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_50_4 : PLift (rest 26 50 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_50 : Rows 26 50 51 := single (bind c_26_50_0.down (bind c_26_50_1.down (bind c_26_50_2.down (bind c_26_50_3.down c_26_50_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_70_0 : PLift (cut 26 70 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_70_1 : PLift (cut 26 70 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_70_2 : PLift (cut 26 70 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_70_3 : PLift (cut 26 70 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_70_4 : PLift (rest 26 70 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_26_70 : Rows 26 70 71 := single (bind c_26_70_0.down (bind c_26_70_1.down (bind c_26_70_2.down (bind c_26_70_3.down c_26_70_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_26_107 : PLift (many 26 107 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_26_107 : Rows 26 107 146 := block c_26_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_7_0 : PLift (cut 27 7 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_7_1 : PLift (cut 27 7 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_7_2 : PLift (cut 27 7 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_7_3 : PLift (cut 27 7 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_7_4 : PLift (rest 27 7 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_7 : Rows 27 7 8 := single (bind c_27_7_0.down (bind c_27_7_1.down (bind c_27_7_2.down (bind c_27_7_3.down c_27_7_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_12_0 : PLift (cut 27 12 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_12_1 : PLift (cut 27 12 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_12_2 : PLift (cut 27 12 22 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_12_3 : PLift (rest 27 12 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_12 : Rows 27 12 13 := single (bind c_27_12_0.down (bind c_27_12_1.down (bind c_27_12_2.down c_27_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_57 : PLift (many 27 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_57 : Rows 27 57 58 := block c_27_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_72_0 : PLift (cut 27 72 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_72_1 : PLift (cut 27 72 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_72_2 : PLift (rest 27 72 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_27_72 : Rows 27 72 73 := single (bind c_27_72_0.down (bind c_27_72_1.down c_27_72_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_75 : PLift (many 27 75 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_75 : Rows 27 75 77 := block c_27_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_93 : PLift (many 27 93 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_93 : Rows 27 93 95 := block c_27_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_27_107 : PLift (many 27 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_27_107 : Rows 27 107 108 := block c_27_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_34_0 : PLift (cut 28 34 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_34_1 : PLift (cut 28 34 13 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_34_2 : PLift (cut 28 34 28 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_34_3 : PLift (cut 28 34 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_34_4 : PLift (rest 28 34 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_34 : Rows 28 34 35 := single (bind c_28_34_0.down (bind c_28_34_1.down (bind c_28_34_2.down (bind c_28_34_3.down c_28_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_56_0 : PLift (cut 28 56 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_56_1 : PLift (rest 28 56 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_56 : Rows 28 56 57 := single (bind c_28_56_0.down c_28_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_63_0 : PLift (cut 28 63 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_63_1 : PLift (cut 28 63 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_63_2 : PLift (rest 28 63 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_63 : Rows 28 63 64 := single (bind c_28_63_0.down (bind c_28_63_1.down c_28_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_69_0 : PLift (cut 28 69 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_69_1 : PLift (cut 28 69 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_69_2 : PLift (cut 28 69 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_69_3 : PLift (cut 28 69 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_69_4 : PLift (cut 28 69 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_69_5 : PLift (cut 28 69 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_69_6 : PLift (rest 28 69 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_69 : Rows 28 69 70 := single (bind c_28_69_0.down (bind c_28_69_1.down (bind c_28_69_2.down (bind c_28_69_3.down (bind c_28_69_4.down (bind c_28_69_5.down c_28_69_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_76_0 : PLift (cut 28 76 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_76_1 : PLift (rest 28 76 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_28_76 : Rows 28 76 77 := single (bind c_28_76_0.down c_28_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_28_95 : PLift (many 28 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_28_95 : Rows 28 95 96 := block c_28_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_2_0 : PLift (cut 29 2 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_2_1 : PLift (rest 29 2 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_2 : Rows 29 2 3 := single (bind c_29_2_0.down c_29_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_5 : PLift (many 29 5 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_5 : Rows 29 5 7 := block c_29_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_11_0 : PLift (cut 29 11 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_11_1 : PLift (rest 29 11 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_11 : Rows 29 11 12 := single (bind c_29_11_0.down c_29_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_35_0 : PLift (cut 29 35 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_35_1 : PLift (cut 29 35 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_35_2 : PLift (rest 29 35 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_35 : Rows 29 35 36 := single (bind c_29_35_0.down (bind c_29_35_1.down c_29_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_77 : PLift (many 29 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_77 : Rows 29 77 78 := block c_29_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_78_0 : PLift (cut 29 78 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_78_1 : PLift (rest 29 78 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_29_78 : Rows 29 78 79 := single (bind c_29_78_0.down c_29_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_29_99 : PLift (many 29 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_29_99 : Rows 29 99 100 := block c_29_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_0_0 : PLift (cut 30 0 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_0_1 : PLift (cut 30 0 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_0_2 : PLift (cut 30 0 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_0_3 : PLift (cut 30 0 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_0_4 : PLift (rest 30 0 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_0 : Rows 30 0 1 := single (bind c_30_0_0.down (bind c_30_0_1.down (bind c_30_0_2.down (bind c_30_0_3.down c_30_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_6_0 : PLift (cut 30 6 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_6_1 : PLift (cut 30 6 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_6_2 : PLift (cut 30 6 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_6_3 : PLift (cut 30 6 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_6_4 : PLift (rest 30 6 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_6 : Rows 30 6 7 := single (bind c_30_6_0.down (bind c_30_6_1.down (bind c_30_6_2.down (bind c_30_6_3.down c_30_6_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_10_0 : PLift (cut 30 10 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_10_1 : PLift (cut 30 10 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_10_2 : PLift (cut 30 10 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_10_3 : PLift (cut 30 10 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_10_4 : PLift (cut 30 10 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_10_5 : PLift (cut 30 10 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_10_6 : PLift (rest 30 10 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_10 : Rows 30 10 11 := single (bind c_30_10_0.down (bind c_30_10_1.down (bind c_30_10_2.down (bind c_30_10_3.down (bind c_30_10_4.down (bind c_30_10_5.down c_30_10_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_17_0 : PLift (cut 30 17 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_17_1 : PLift (cut 30 17 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_17_2 : PLift (cut 30 17 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_17_3 : PLift (cut 30 17 22 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_17_4 : PLift (cut 30 17 32 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_17_5 : PLift (rest 30 17 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_17 : Rows 30 17 18 := single (bind c_30_17_0.down (bind c_30_17_1.down (bind c_30_17_2.down (bind c_30_17_3.down (bind c_30_17_4.down c_30_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_0 : PLift (cut 30 19 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_1 : PLift (cut 30 19 3 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_2 : PLift (cut 30 19 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_3 : PLift (cut 30 19 16 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_4 : PLift (cut 30 19 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_5 : PLift (cut 30 19 34 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_6 : PLift (cut 30 19 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_19_7 : PLift (rest 30 19 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_19 : Rows 30 19 20 := single (bind c_30_19_0.down (bind c_30_19_1.down (bind c_30_19_2.down (bind c_30_19_3.down (bind c_30_19_4.down (bind c_30_19_5.down (bind c_30_19_6.down c_30_19_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_51_0 : PLift (cut 30 51 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_51_1 : PLift (cut 30 51 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_51_2 : PLift (cut 30 51 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_51_3 : PLift (rest 30 51 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_51 : Rows 30 51 52 := single (bind c_30_51_0.down (bind c_30_51_1.down (bind c_30_51_2.down c_30_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_79_0 : PLift (cut 30 79 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_79_1 : PLift (cut 30 79 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_79_2 : PLift (rest 30 79 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_79 : Rows 30 79 80 := single (bind c_30_79_0.down (bind c_30_79_1.down c_30_79_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_80_0 : PLift (cut 30 80 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_80_1 : PLift (rest 30 80 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_30_80 : Rows 30 80 81 := single (bind c_30_80_0.down c_30_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_30_99 : PLift (many 30 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_30_99 : Rows 30 99 100 := block c_30_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_4_0 : PLift (cut 31 4 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_4_1 : PLift (cut 31 4 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_4_2 : PLift (cut 31 4 17 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_4_3 : PLift (rest 31 4 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_4 : Rows 31 4 5 := single (bind c_31_4_0.down (bind c_31_4_1.down (bind c_31_4_2.down c_31_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_0 : PLift (cut 31 35 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_1 : PLift (cut 31 35 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_2 : PLift (cut 31 35 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_3 : PLift (cut 31 35 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_4 : PLift (cut 31 35 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_5 : PLift (cut 31 35 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_6 : PLift (cut 31 35 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_7 : PLift (cut 31 35 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_8 : PLift (cut 31 35 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_9 : PLift (cut 31 35 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_10 : PLift (cut 31 35 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_11 : PLift (cut 31 35 32 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_12 : PLift (cut 31 35 34 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_13 : PLift (cut 31 35 38 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_35_14 : PLift (rest 31 35 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_35 : Rows 31 35 36 := single (bind c_31_35_0.down (bind c_31_35_1.down (bind c_31_35_2.down (bind c_31_35_3.down (bind c_31_35_4.down (bind c_31_35_5.down (bind c_31_35_6.down (bind c_31_35_7.down (bind c_31_35_8.down (bind c_31_35_9.down (bind c_31_35_10.down (bind c_31_35_11.down (bind c_31_35_12.down (bind c_31_35_13.down c_31_35_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_0 : PLift (cut 31 62 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_1 : PLift (cut 31 62 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_2 : PLift (cut 31 62 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_3 : PLift (cut 31 62 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_4 : PLift (cut 31 62 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_5 : PLift (cut 31 62 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_6 : PLift (cut 31 62 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_62_7 : PLift (rest 31 62 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_62 : Rows 31 62 63 := single (bind c_31_62_0.down (bind c_31_62_1.down (bind c_31_62_2.down (bind c_31_62_3.down (bind c_31_62_4.down (bind c_31_62_5.down (bind c_31_62_6.down c_31_62_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_84_0 : PLift (cut 31 84 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_84_1 : PLift (rest 31 84 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_84 : Rows 31 84 85 := single (bind c_31_84_0.down c_31_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_91_0 : PLift (cut 31 91 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_91_1 : PLift (cut 31 91 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_91_2 : PLift (rest 31 91 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_91 : Rows 31 91 92 := single (bind c_31_91_0.down (bind c_31_91_1.down c_31_91_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_109_0 : PLift (cut 31 109 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_31_109_1 : PLift (rest 31 109 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_31_109 : Rows 31 109 110 := single (bind c_31_109_0.down c_31_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_1_0 : PLift (cut 32 1 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_1_1 : PLift (cut 32 1 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_1_2 : PLift (cut 32 1 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_1_3 : PLift (cut 32 1 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_1_4 : PLift (rest 32 1 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_1 : Rows 32 1 2 := single (bind c_32_1_0.down (bind c_32_1_1.down (bind c_32_1_2.down (bind c_32_1_3.down c_32_1_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_11_0 : PLift (cut 32 11 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_11_1 : PLift (rest 32 11 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_11 : Rows 32 11 12 := single (bind c_32_11_0.down c_32_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_42 : PLift (many 32 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_42 : Rows 32 42 43 := block c_32_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_43 : PLift (many 32 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_43 : Rows 32 43 44 := block c_32_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_45 : PLift (many 32 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_45 : Rows 32 45 46 := block c_32_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_60_0 : PLift (cut 32 60 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_60_1 : PLift (cut 32 60 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_60_2 : PLift (cut 32 60 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_60_3 : PLift (rest 32 60 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_60 : Rows 32 60 61 := single (bind c_32_60_0.down (bind c_32_60_1.down (bind c_32_60_2.down c_32_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_61_0 : PLift (cut 32 61 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_61_1 : PLift (cut 32 61 19 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_61_2 : PLift (rest 32 61 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_61 : Rows 32 61 62 := single (bind c_32_61_0.down (bind c_32_61_1.down c_32_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_66 : PLift (many 32 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_32_66 : Rows 32 66 67 := block c_32_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_99_0 : PLift (cut 32 99 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_99_1 : PLift (rest 32 99 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_99 : Rows 32 99 100 := single (bind c_32_99_0.down c_32_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_113_0 : PLift (cut 32 113 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_113_1 : PLift (cut 32 113 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_32_113_2 : PLift (rest 32 113 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_32_113 : Rows 32 113 114 := single (bind c_32_113_0.down (bind c_32_113_1.down c_32_113_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_7_0 : PLift (cut 33 7 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_7_1 : PLift (cut 33 7 11 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_7_2 : PLift (rest 33 7 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_7 : Rows 33 7 8 := single (bind c_33_7_0.down (bind c_33_7_1.down c_33_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_24_0 : PLift (cut 33 24 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_24_1 : PLift (cut 33 24 14 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_24_2 : PLift (cut 33 24 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_24_3 : PLift (rest 33 24 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_24 : Rows 33 24 25 := single (bind c_33_24_0.down (bind c_33_24_1.down (bind c_33_24_2.down c_33_24_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_33_0 : PLift (cut 33 33 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_33_1 : PLift (cut 33 33 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_33_2 : PLift (cut 33 33 23 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_33_3 : PLift (cut 33 33 36 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_33_4 : PLift (rest 33 33 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_33 : Rows 33 33 34 := single (bind c_33_33_0.down (bind c_33_33_1.down (bind c_33_33_2.down (bind c_33_33_3.down c_33_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_40_0 : PLift (cut 33 40 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_40_1 : PLift (cut 33 40 20 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_40_2 : PLift (cut 33 40 32 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_40_3 : PLift (rest 33 40 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_40 : Rows 33 40 41 := single (bind c_33_40_0.down (bind c_33_40_1.down (bind c_33_40_2.down c_33_40_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_59_0 : PLift (cut 33 59 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_59_1 : PLift (rest 33 59 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_59 : Rows 33 59 60 := single (bind c_33_59_0.down c_33_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_70_0 : PLift (cut 33 70 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_70_1 : PLift (rest 33 70 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_70 : Rows 33 70 71 := single (bind c_33_70_0.down c_33_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_75_0 : PLift (cut 33 75 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_75_1 : PLift (cut 33 75 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_75_2 : PLift (cut 33 75 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_75_3 : PLift (cut 33 75 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_75_4 : PLift (rest 33 75 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_33_75 : Rows 33 75 76 := single (bind c_33_75_0.down (bind c_33_75_1.down (bind c_33_75_2.down (bind c_33_75_3.down c_33_75_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_33_93 : PLift (many 33 93 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_33_93 : Rows 33 93 96 := block c_33_93.down

end KThree.SupportBatch3
