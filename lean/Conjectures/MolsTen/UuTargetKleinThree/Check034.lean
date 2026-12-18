import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_5_0 : PLift (cut 34 5 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_5_1 : PLift (rest 34 5 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_5 : Rows 34 5 6 := single (bind c_34_5_0.down c_34_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_13_0 : PLift (cut 34 13 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_13_1 : PLift (rest 34 13 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_13 : Rows 34 13 14 := single (bind c_34_13_0.down c_34_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_38_0 : PLift (cut 34 38 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_38_1 : PLift (cut 34 38 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_38_2 : PLift (cut 34 38 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_38_3 : PLift (cut 34 38 34 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_38_4 : PLift (cut 34 38 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_38_5 : PLift (cut 34 38 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_38_6 : PLift (rest 34 38 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_38 : Rows 34 38 39 := single (bind c_34_38_0.down (bind c_34_38_1.down (bind c_34_38_2.down (bind c_34_38_3.down (bind c_34_38_4.down (bind c_34_38_5.down c_34_38_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_68_0 : PLift (cut 34 68 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_68_1 : PLift (cut 34 68 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_68_2 : PLift (rest 34 68 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_68 : Rows 34 68 69 := single (bind c_34_68_0.down (bind c_34_68_1.down c_34_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_74_0 : PLift (cut 34 74 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_74_1 : PLift (rest 34 74 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_74 : Rows 34 74 75 := single (bind c_34_74_0.down c_34_74_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_109 : PLift (many 34 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_109 : Rows 34 109 110 := block c_34_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_112 : PLift (many 34 112 42 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_112 : Rows 34 112 154 := block c_34_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_27_0 : PLift (cut 35 27 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_27_1 : PLift (cut 35 27 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_27_2 : PLift (cut 35 27 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_27_3 : PLift (cut 35 27 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_27_4 : PLift (cut 35 27 37 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_27_5 : PLift (cut 35 27 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_27_6 : PLift (rest 35 27 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_27 : Rows 35 27 28 := single (bind c_35_27_0.down (bind c_35_27_1.down (bind c_35_27_2.down (bind c_35_27_3.down (bind c_35_27_4.down (bind c_35_27_5.down c_35_27_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_32_0 : PLift (cut 35 32 0 47 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_32_1 : PLift (rest 35 32 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_32 : Rows 35 32 33 := single (bind c_35_32_0.down c_35_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_38_0 : PLift (cut 35 38 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_38_1 : PLift (cut 35 38 24 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_38_2 : PLift (cut 35 38 40 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_38_3 : PLift (rest 35 38 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_38 : Rows 35 38 39 := single (bind c_35_38_0.down (bind c_35_38_1.down (bind c_35_38_2.down c_35_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_50_0 : PLift (cut 35 50 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_50_1 : PLift (cut 35 50 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_50_2 : PLift (rest 35 50 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_50 : Rows 35 50 51 := single (bind c_35_50_0.down (bind c_35_50_1.down c_35_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_60_0 : PLift (cut 35 60 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_60_1 : PLift (cut 35 60 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_60_2 : PLift (cut 35 60 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_60_3 : PLift (cut 35 60 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_60_4 : PLift (cut 35 60 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_60_5 : PLift (cut 35 60 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_60_6 : PLift (rest 35 60 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_60 : Rows 35 60 61 := single (bind c_35_60_0.down (bind c_35_60_1.down (bind c_35_60_2.down (bind c_35_60_3.down (bind c_35_60_4.down (bind c_35_60_5.down c_35_60_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_82 : PLift (many 35 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_82 : Rows 35 82 84 := block c_35_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_87 : PLift (many 35 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_87 : Rows 35 87 89 := block c_35_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_90 : PLift (many 35 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_90 : Rows 35 90 91 := block c_35_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_91 : PLift (many 35 91 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_91 : Rows 35 91 92 := block c_35_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_94 : PLift (many 35 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_94 : Rows 35 94 95 := block c_35_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_15_0 : PLift (cut 36 15 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_15_1 : PLift (cut 36 15 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_15_2 : PLift (cut 36 15 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_15_3 : PLift (cut 36 15 21 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_15_4 : PLift (rest 36 15 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_15 : Rows 36 15 16 := single (bind c_36_15_0.down (bind c_36_15_1.down (bind c_36_15_2.down (bind c_36_15_3.down c_36_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_19_0 : PLift (cut 36 19 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_19_1 : PLift (cut 36 19 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_19_2 : PLift (rest 36 19 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_19 : Rows 36 19 20 := single (bind c_36_19_0.down (bind c_36_19_1.down c_36_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_25_0 : PLift (cut 36 25 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_25_1 : PLift (cut 36 25 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_25_2 : PLift (cut 36 25 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_25_3 : PLift (cut 36 25 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_25_4 : PLift (rest 36 25 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_25 : Rows 36 25 26 := single (bind c_36_25_0.down (bind c_36_25_1.down (bind c_36_25_2.down (bind c_36_25_3.down c_36_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_32_0 : PLift (cut 36 32 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_32_1 : PLift (cut 36 32 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_32_2 : PLift (cut 36 32 14 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_32_3 : PLift (rest 36 32 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_32 : Rows 36 32 33 := single (bind c_36_32_0.down (bind c_36_32_1.down (bind c_36_32_2.down c_36_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_37_0 : PLift (cut 36 37 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_37_1 : PLift (rest 36 37 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_37 : Rows 36 37 38 := single (bind c_36_37_0.down c_36_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_100_0 : PLift (cut 36 100 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_100_1 : PLift (rest 36 100 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_100 : Rows 36 100 101 := single (bind c_36_100_0.down c_36_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_1 : PLift (many 37 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_1 : Rows 37 1 2 := block c_37_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_0 : PLift (cut 37 8 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_1 : PLift (cut 37 8 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_2 : PLift (cut 37 8 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_3 : PLift (cut 37 8 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_4 : PLift (cut 37 8 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_5 : PLift (cut 37 8 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_6 : PLift (cut 37 8 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_7 : PLift (cut 37 8 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_8_8 : PLift (rest 37 8 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_8 : Rows 37 8 9 := single (bind c_37_8_0.down (bind c_37_8_1.down (bind c_37_8_2.down (bind c_37_8_3.down (bind c_37_8_4.down (bind c_37_8_5.down (bind c_37_8_6.down (bind c_37_8_7.down c_37_8_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_17_0 : PLift (cut 37 17 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_17_1 : PLift (cut 37 17 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_17_2 : PLift (cut 37 17 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_17_3 : PLift (cut 37 17 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_17_4 : PLift (cut 37 17 31 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_17_5 : PLift (cut 37 17 38 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_17_6 : PLift (rest 37 17 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_17 : Rows 37 17 18 := single (bind c_37_17_0.down (bind c_37_17_1.down (bind c_37_17_2.down (bind c_37_17_3.down (bind c_37_17_4.down (bind c_37_17_5.down c_37_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_26_0 : PLift (cut 37 26 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_26_1 : PLift (cut 37 26 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_26_2 : PLift (cut 37 26 20 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_26_3 : PLift (rest 37 26 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_26 : Rows 37 26 27 := single (bind c_37_26_0.down (bind c_37_26_1.down (bind c_37_26_2.down c_37_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_34_0 : PLift (cut 37 34 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_34_1 : PLift (cut 37 34 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_34_2 : PLift (cut 37 34 21 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_34_3 : PLift (cut 37 34 36 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_34_4 : PLift (rest 37 34 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_34 : Rows 37 34 35 := single (bind c_37_34_0.down (bind c_37_34_1.down (bind c_37_34_2.down (bind c_37_34_3.down c_37_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_50_0 : PLift (cut 37 50 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_50_1 : PLift (cut 37 50 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_50_2 : PLift (cut 37 50 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_50_3 : PLift (cut 37 50 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_50_4 : PLift (rest 37 50 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_50 : Rows 37 50 51 := single (bind c_37_50_0.down (bind c_37_50_1.down (bind c_37_50_2.down (bind c_37_50_3.down c_37_50_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_76_0 : PLift (cut 37 76 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_76_1 : PLift (rest 37 76 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_76 : Rows 37 76 77 := single (bind c_37_76_0.down c_37_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_79_0 : PLift (cut 37 79 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_79_1 : PLift (cut 37 79 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_79_2 : PLift (rest 37 79 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_79 : Rows 37 79 80 := single (bind c_37_79_0.down (bind c_37_79_1.down c_37_79_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_80_0 : PLift (cut 37 80 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_80_1 : PLift (rest 37 80 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_80 : Rows 37 80 81 := single (bind c_37_80_0.down c_37_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_93_0 : PLift (cut 37 93 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_93_1 : PLift (rest 37 93 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_93 : Rows 37 93 94 := single (bind c_37_93_0.down c_37_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_112_0 : PLift (cut 37 112 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_112_1 : PLift (cut 37 112 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_112_2 : PLift (rest 37 112 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_112 : Rows 37 112 113 := single (bind c_37_112_0.down (bind c_37_112_1.down c_37_112_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_113_0 : PLift (cut 37 113 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_113_1 : PLift (rest 37 113 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_113 : Rows 37 113 114 := single (bind c_37_113_0.down c_37_113_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_14_0 : PLift (cut 38 14 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_14_1 : PLift (cut 38 14 10 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_14_2 : PLift (cut 38 14 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_14_3 : PLift (cut 38 14 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_14_4 : PLift (rest 38 14 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_14 : Rows 38 14 15 := single (bind c_38_14_0.down (bind c_38_14_1.down (bind c_38_14_2.down (bind c_38_14_3.down c_38_14_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_0 : PLift (cut 38 41 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_1 : PLift (cut 38 41 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_2 : PLift (cut 38 41 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_3 : PLift (cut 38 41 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_4 : PLift (cut 38 41 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_5 : PLift (cut 38 41 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_6 : PLift (cut 38 41 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_41_7 : PLift (rest 38 41 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_41 : Rows 38 41 42 := single (bind c_38_41_0.down (bind c_38_41_1.down (bind c_38_41_2.down (bind c_38_41_3.down (bind c_38_41_4.down (bind c_38_41_5.down (bind c_38_41_6.down c_38_41_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_56_0 : PLift (cut 38 56 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_56_1 : PLift (cut 38 56 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_56_2 : PLift (cut 38 56 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_56_3 : PLift (cut 38 56 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_56_4 : PLift (cut 38 56 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_56_5 : PLift (rest 38 56 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_56 : Rows 38 56 57 := single (bind c_38_56_0.down (bind c_38_56_1.down (bind c_38_56_2.down (bind c_38_56_3.down (bind c_38_56_4.down c_38_56_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_0 : PLift (cut 38 58 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_1 : PLift (cut 38 58 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_2 : PLift (cut 38 58 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_3 : PLift (cut 38 58 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_4 : PLift (cut 38 58 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_5 : PLift (cut 38 58 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_6 : PLift (cut 38 58 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_58_7 : PLift (rest 38 58 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_58 : Rows 38 58 59 := single (bind c_38_58_0.down (bind c_38_58_1.down (bind c_38_58_2.down (bind c_38_58_3.down (bind c_38_58_4.down (bind c_38_58_5.down (bind c_38_58_6.down c_38_58_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_0 : PLift (cut 38 60 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_1 : PLift (cut 38 60 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_2 : PLift (cut 38 60 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_3 : PLift (cut 38 60 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_4 : PLift (cut 38 60 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_5 : PLift (cut 38 60 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_6 : PLift (cut 38 60 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_7 : PLift (cut 38 60 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_60_8 : PLift (rest 38 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_60 : Rows 38 60 61 := single (bind c_38_60_0.down (bind c_38_60_1.down (bind c_38_60_2.down (bind c_38_60_3.down (bind c_38_60_4.down (bind c_38_60_5.down (bind c_38_60_6.down (bind c_38_60_7.down c_38_60_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_66_0 : PLift (cut 38 66 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_66_1 : PLift (cut 38 66 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_66_2 : PLift (cut 38 66 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_66_3 : PLift (cut 38 66 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_66_4 : PLift (rest 38 66 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_66 : Rows 38 66 67 := single (bind c_38_66_0.down (bind c_38_66_1.down (bind c_38_66_2.down (bind c_38_66_3.down c_38_66_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_80_0 : PLift (cut 38 80 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_80_1 : PLift (rest 38 80 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_80 : Rows 38 80 81 := single (bind c_38_80_0.down c_38_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_90_0 : PLift (cut 38 90 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_90_1 : PLift (cut 38 90 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_90_2 : PLift (rest 38 90 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_90 : Rows 38 90 91 := single (bind c_38_90_0.down (bind c_38_90_1.down c_38_90_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_107_0 : PLift (cut 38 107 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_107_1 : PLift (cut 38 107 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_107_2 : PLift (rest 38 107 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_107 : Rows 38 107 108 := single (bind c_38_107_0.down (bind c_38_107_1.down c_38_107_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_109_0 : PLift (cut 38 109 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_109_1 : PLift (rest 38 109 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_109 : Rows 38 109 110 := single (bind c_38_109_0.down c_38_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_4_0 : PLift (cut 39 4 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_4_1 : PLift (rest 39 4 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_4 : Rows 39 4 5 := single (bind c_39_4_0.down c_39_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_5_0 : PLift (cut 39 5 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_5_1 : PLift (cut 39 5 5 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_5_2 : PLift (rest 39 5 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_5 : Rows 39 5 6 := single (bind c_39_5_0.down (bind c_39_5_1.down c_39_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_21_0 : PLift (cut 39 21 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_21_1 : PLift (cut 39 21 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_21_2 : PLift (cut 39 21 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_21_3 : PLift (cut 39 21 33 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_21_4 : PLift (rest 39 21 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_21 : Rows 39 21 22 := single (bind c_39_21_0.down (bind c_39_21_1.down (bind c_39_21_2.down (bind c_39_21_3.down c_39_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_33_0 : PLift (cut 39 33 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_33_1 : PLift (cut 39 33 21 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_33_2 : PLift (cut 39 33 33 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_33_3 : PLift (rest 39 33 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_33 : Rows 39 33 34 := single (bind c_39_33_0.down (bind c_39_33_1.down (bind c_39_33_2.down c_39_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_49 : PLift (many 39 49 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_49 : Rows 39 49 51 := block c_39_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_52 : PLift (many 39 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_52 : Rows 39 52 53 := block c_39_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_59_0 : PLift (cut 39 59 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_59_1 : PLift (cut 39 59 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_59_2 : PLift (cut 39 59 16 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_59_3 : PLift (rest 39 59 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_59 : Rows 39 59 60 := single (bind c_39_59_0.down (bind c_39_59_1.down (bind c_39_59_2.down c_39_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_61_0 : PLift (cut 39 61 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_61_1 : PLift (cut 39 61 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_61_2 : PLift (cut 39 61 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_61_3 : PLift (cut 39 61 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_61_4 : PLift (rest 39 61 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_61 : Rows 39 61 62 := single (bind c_39_61_0.down (bind c_39_61_1.down (bind c_39_61_2.down (bind c_39_61_3.down c_39_61_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_74_0 : PLift (cut 39 74 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_74_1 : PLift (cut 39 74 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_74_2 : PLift (cut 39 74 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_74_3 : PLift (rest 39 74 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_74 : Rows 39 74 75 := single (bind c_39_74_0.down (bind c_39_74_1.down (bind c_39_74_2.down c_39_74_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_75 : PLift (many 39 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_75 : Rows 39 75 76 := block c_39_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_107 : PLift (many 39 107 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_107 : Rows 39 107 109 := block c_39_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_0_0 : PLift (cut 40 0 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_0_1 : PLift (rest 40 0 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_0 : Rows 40 0 1 := single (bind c_40_0_0.down c_40_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_3_0 : PLift (cut 40 3 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_3_1 : PLift (cut 40 3 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_3_2 : PLift (rest 40 3 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_3 : Rows 40 3 4 := single (bind c_40_3_0.down (bind c_40_3_1.down c_40_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_4_0 : PLift (cut 40 4 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_4_1 : PLift (rest 40 4 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_4 : Rows 40 4 5 := single (bind c_40_4_0.down c_40_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_27_0 : PLift (cut 40 27 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_27_1 : PLift (cut 40 27 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_27_2 : PLift (cut 40 27 17 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_27_3 : PLift (cut 40 27 27 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_27_4 : PLift (rest 40 27 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_27 : Rows 40 27 28 := single (bind c_40_27_0.down (bind c_40_27_1.down (bind c_40_27_2.down (bind c_40_27_3.down c_40_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_0 : PLift (cut 40 30 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_1 : PLift (cut 40 30 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_2 : PLift (cut 40 30 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_3 : PLift (cut 40 30 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_4 : PLift (cut 40 30 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_5 : PLift (cut 40 30 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_6 : PLift (cut 40 30 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_30_7 : PLift (rest 40 30 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_30 : Rows 40 30 31 := single (bind c_40_30_0.down (bind c_40_30_1.down (bind c_40_30_2.down (bind c_40_30_3.down (bind c_40_30_4.down (bind c_40_30_5.down (bind c_40_30_6.down c_40_30_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_32_0 : PLift (cut 40 32 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_32_1 : PLift (cut 40 32 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_32_2 : PLift (cut 40 32 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_32_3 : PLift (cut 40 32 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_32_4 : PLift (cut 40 32 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_32_5 : PLift (rest 40 32 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_32 : Rows 40 32 33 := single (bind c_40_32_0.down (bind c_40_32_1.down (bind c_40_32_2.down (bind c_40_32_3.down (bind c_40_32_4.down c_40_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_38_0 : PLift (cut 40 38 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_38_1 : PLift (cut 40 38 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_38_2 : PLift (cut 40 38 28 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_38_3 : PLift (rest 40 38 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_38 : Rows 40 38 39 := single (bind c_40_38_0.down (bind c_40_38_1.down (bind c_40_38_2.down c_40_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_49_0 : PLift (cut 40 49 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_49_1 : PLift (cut 40 49 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_49_2 : PLift (rest 40 49 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_49 : Rows 40 49 50 := single (bind c_40_49_0.down (bind c_40_49_1.down c_40_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_71_0 : PLift (cut 40 71 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_71_1 : PLift (cut 40 71 23 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_71_2 : PLift (rest 40 71 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_71 : Rows 40 71 72 := single (bind c_40_71_0.down (bind c_40_71_1.down c_40_71_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_80 : PLift (many 40 80 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_80 : Rows 40 80 82 := block c_40_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_96_0 : PLift (cut 40 96 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_96_1 : PLift (rest 40 96 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_96 : Rows 40 96 97 := single (bind c_40_96_0.down c_40_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_99 : PLift (many 40 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_99 : Rows 40 99 100 := block c_40_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_15_0 : PLift (cut 41 15 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_15_1 : PLift (rest 41 15 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_15 : Rows 41 15 16 := single (bind c_41_15_0.down c_41_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_23_0 : PLift (cut 41 23 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_23_1 : PLift (cut 41 23 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_23_2 : PLift (cut 41 23 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_23_3 : PLift (rest 41 23 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_23 : Rows 41 23 24 := single (bind c_41_23_0.down (bind c_41_23_1.down (bind c_41_23_2.down c_41_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_45_0 : PLift (cut 41 45 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_45_1 : PLift (cut 41 45 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_45_2 : PLift (rest 41 45 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_45 : Rows 41 45 46 := single (bind c_41_45_0.down (bind c_41_45_1.down c_41_45_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_73_0 : PLift (cut 41 73 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_73_1 : PLift (cut 41 73 10 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_73_2 : PLift (rest 41 73 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_73 : Rows 41 73 74 := single (bind c_41_73_0.down (bind c_41_73_1.down c_41_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_109_0 : PLift (cut 41 109 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_109_1 : PLift (rest 41 109 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_109 : Rows 41 109 110 := single (bind c_41_109_0.down c_41_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_0 : PLift (cut 42 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_1 : PLift (cut 42 13 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_2 : PLift (cut 42 13 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_3 : PLift (cut 42 13 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_4 : PLift (cut 42 13 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_5 : PLift (cut 42 13 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_6 : PLift (cut 42 13 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_7 : PLift (cut 42 13 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_8 : PLift (cut 42 13 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_13_9 : PLift (rest 42 13 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_13 : Rows 42 13 14 := single (bind c_42_13_0.down (bind c_42_13_1.down (bind c_42_13_2.down (bind c_42_13_3.down (bind c_42_13_4.down (bind c_42_13_5.down (bind c_42_13_6.down (bind c_42_13_7.down (bind c_42_13_8.down c_42_13_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_14_0 : PLift (cut 42 14 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_14_1 : PLift (rest 42 14 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_14 : Rows 42 14 15 := single (bind c_42_14_0.down c_42_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_42 : PLift (many 42 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_42 : Rows 42 42 43 := block c_42_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_45 : PLift (many 42 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_45 : Rows 42 45 47 := block c_42_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_50 : PLift (many 42 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_50 : Rows 42 50 51 := block c_42_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_109 : PLift (many 42 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_109 : Rows 42 109 110 := block c_42_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_61_0 : PLift (cut 43 61 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_61_1 : PLift (cut 43 61 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_61_2 : PLift (cut 43 61 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_61_3 : PLift (cut 43 61 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_61_4 : PLift (rest 43 61 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_61 : Rows 43 61 62 := single (bind c_43_61_0.down (bind c_43_61_1.down (bind c_43_61_2.down (bind c_43_61_3.down c_43_61_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_74_0 : PLift (cut 43 74 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_74_1 : PLift (rest 43 74 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_74 : Rows 43 74 75 := single (bind c_43_74_0.down c_43_74_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_90 : PLift (many 43 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_90 : Rows 43 90 92 := block c_43_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_108 : PLift (many 43 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_108 : Rows 43 108 109 := block c_43_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_4_0 : PLift (cut 44 4 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_4_1 : PLift (rest 44 4 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_4 : Rows 44 4 5 := single (bind c_44_4_0.down c_44_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_67 : PLift (many 44 67 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_67 : Rows 44 67 68 := block c_44_67.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_68 : PLift (many 44 68 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_68 : Rows 44 68 76 := block c_44_68.down

end KThree.SupportBatch3
