import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_21_0 : PLift (cut 69 21 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_21_1 : PLift (cut 69 21 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_21_2 : PLift (rest 69 21 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_21 : Rows 69 21 22 := single (bind c_69_21_0.down (bind c_69_21_1.down c_69_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_29_0 : PLift (cut 69 29 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_29_1 : PLift (cut 69 29 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_29_2 : PLift (rest 69 29 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_29 : Rows 69 29 30 := single (bind c_69_29_0.down (bind c_69_29_1.down c_69_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_21_0 : PLift (cut 70 21 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_21_1 : PLift (cut 70 21 6 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_21_2 : PLift (cut 70 21 21 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_21_3 : PLift (rest 70 21 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_21 : Rows 70 21 22 := single (bind c_70_21_0.down (bind c_70_21_1.down (bind c_70_21_2.down c_70_21_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_32 : PLift (many 70 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_70_32 : Rows 70 32 33 := block c_70_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_33_0 : PLift (cut 70 33 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_33_1 : PLift (cut 70 33 15 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_33_2 : PLift (cut 70 33 32 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_33_3 : PLift (rest 70 33 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_33 : Rows 70 33 34 := single (bind c_70_33_0.down (bind c_70_33_1.down (bind c_70_33_2.down c_70_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_48_0 : PLift (cut 70 48 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_48_1 : PLift (rest 70 48 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_48 : Rows 70 48 49 := single (bind c_70_48_0.down c_70_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_66 : PLift (many 70 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_70_66 : Rows 70 66 67 := block c_70_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_83_0 : PLift (cut 70 83 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_83_1 : PLift (rest 70 83 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_83 : Rows 70 83 84 := single (bind c_70_83_0.down c_70_83_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_85_0 : PLift (cut 70 85 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_85_1 : PLift (cut 70 85 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_85_2 : PLift (rest 70 85 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_85 : Rows 70 85 86 := single (bind c_70_85_0.down (bind c_70_85_1.down c_70_85_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_103_0 : PLift (cut 70 103 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_103_1 : PLift (rest 70 103 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_103 : Rows 70 103 104 := single (bind c_70_103_0.down c_70_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_10 : PLift (many 71 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_10 : Rows 71 10 11 := block c_71_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_11_0 : PLift (cut 71 11 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_11_1 : PLift (cut 71 11 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_11_2 : PLift (rest 71 11 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_11 : Rows 71 11 12 := single (bind c_71_11_0.down (bind c_71_11_1.down c_71_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_19_0 : PLift (cut 71 19 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_19_1 : PLift (cut 71 19 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_19_2 : PLift (rest 71 19 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_19 : Rows 71 19 20 := single (bind c_71_19_0.down (bind c_71_19_1.down c_71_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_0 : PLift (cut 71 22 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_1 : PLift (cut 71 22 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_2 : PLift (cut 71 22 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_3 : PLift (cut 71 22 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_4 : PLift (cut 71 22 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_5 : PLift (cut 71 22 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_6 : PLift (cut 71 22 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_7 : PLift (cut 71 22 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_8 : PLift (cut 71 22 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_22_9 : PLift (rest 71 22 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_22 : Rows 71 22 23 := single (bind c_71_22_0.down (bind c_71_22_1.down (bind c_71_22_2.down (bind c_71_22_3.down (bind c_71_22_4.down (bind c_71_22_5.down (bind c_71_22_6.down (bind c_71_22_7.down (bind c_71_22_8.down c_71_22_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_23_0 : PLift (cut 71 23 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_23_1 : PLift (cut 71 23 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_23_2 : PLift (cut 71 23 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_23_3 : PLift (cut 71 23 29 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_23_4 : PLift (rest 71 23 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_23 : Rows 71 23 24 := single (bind c_71_23_0.down (bind c_71_23_1.down (bind c_71_23_2.down (bind c_71_23_3.down c_71_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_52 : PLift (many 71 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_52 : Rows 71 52 53 := block c_71_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_72_0 : PLift (cut 71 72 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_72_1 : PLift (rest 71 72 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_72 : Rows 71 72 73 := single (bind c_71_72_0.down c_71_72_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_106_0 : PLift (cut 71 106 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_106_1 : PLift (rest 71 106 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_106 : Rows 71 106 107 := single (bind c_71_106_0.down c_71_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_115 : PLift (many 71 115 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_115 : Rows 71 115 150 := block c_71_115.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_0 : PLift (many 72 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_72_0 : Rows 72 0 1 := block c_72_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_14_0 : PLift (cut 72 14 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_14_1 : PLift (cut 72 14 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_14_2 : PLift (cut 72 14 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_14_3 : PLift (rest 72 14 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_14 : Rows 72 14 15 := single (bind c_72_14_0.down (bind c_72_14_1.down (bind c_72_14_2.down c_72_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_16 : PLift (many 72 16 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_72_16 : Rows 72 16 17 := block c_72_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_17_0 : PLift (cut 72 17 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_17_1 : PLift (cut 72 17 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_17_2 : PLift (rest 72 17 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_17 : Rows 72 17 18 := single (bind c_72_17_0.down (bind c_72_17_1.down c_72_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_15 : PLift (many 73 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_73_15 : Rows 73 15 16 := block c_73_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_3_0 : PLift (cut 74 3 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_3_1 : PLift (cut 74 3 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_3_2 : PLift (rest 74 3 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_3 : Rows 74 3 4 := single (bind c_74_3_0.down (bind c_74_3_1.down c_74_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_7_0 : PLift (cut 74 7 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_7_1 : PLift (rest 74 7 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_7 : Rows 74 7 8 := single (bind c_74_7_0.down c_74_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_18_0 : PLift (cut 74 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_18_1 : PLift (rest 74 18 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_18 : Rows 74 18 19 := single (bind c_74_18_0.down c_74_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_4_0 : PLift (cut 75 4 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_4_1 : PLift (cut 75 4 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_4_2 : PLift (cut 75 4 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_4_3 : PLift (rest 75 4 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_4 : Rows 75 4 5 := single (bind c_75_4_0.down (bind c_75_4_1.down (bind c_75_4_2.down c_75_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_30 : PLift (many 75 30 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_30 : Rows 75 30 32 := block c_75_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_3_0 : PLift (cut 76 3 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_3_1 : PLift (cut 76 3 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_3_2 : PLift (rest 76 3 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_3 : Rows 76 3 4 := single (bind c_76_3_0.down (bind c_76_3_1.down c_76_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_16_0 : PLift (cut 76 16 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_16_1 : PLift (cut 76 16 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_16_2 : PLift (rest 76 16 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_16 : Rows 76 16 17 := single (bind c_76_16_0.down (bind c_76_16_1.down c_76_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_22_0 : PLift (cut 76 22 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_22_1 : PLift (cut 76 22 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_22_2 : PLift (cut 76 22 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_22_3 : PLift (rest 76 22 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_22 : Rows 76 22 23 := single (bind c_76_22_0.down (bind c_76_22_1.down (bind c_76_22_2.down c_76_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_23_0 : PLift (cut 76 23 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_23_1 : PLift (cut 76 23 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_23_2 : PLift (cut 76 23 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_23_3 : PLift (cut 76 23 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_23_4 : PLift (rest 76 23 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_23 : Rows 76 23 24 := single (bind c_76_23_0.down (bind c_76_23_1.down (bind c_76_23_2.down (bind c_76_23_3.down c_76_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_24_0 : PLift (cut 76 24 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_24_1 : PLift (cut 76 24 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_24_2 : PLift (rest 76 24 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_24 : Rows 76 24 25 := single (bind c_76_24_0.down (bind c_76_24_1.down c_76_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_30 : PLift (many 76 30 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_76_30 : Rows 76 30 33 := block c_76_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_44 : PLift (many 76 44 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_76_44 : Rows 76 44 46 := block c_76_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_5 : PLift (many 77 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_5 : Rows 77 5 6 := block c_77_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_35 : PLift (many 77 35 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_35 : Rows 77 35 37 := block c_77_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_14_0 : PLift (cut 78 14 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_14_1 : PLift (rest 78 14 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_14 : Rows 78 14 15 := single (bind c_78_14_0.down c_78_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_17 : PLift (many 78 17 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_78_17 : Rows 78 17 19 := block c_78_17.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_43 : PLift (many 78 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_78_43 : Rows 78 43 44 := block c_78_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_50_0 : PLift (cut 78 50 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_50_1 : PLift (cut 78 50 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_50_2 : PLift (rest 78 50 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_50 : Rows 78 50 51 := single (bind c_78_50_0.down (bind c_78_50_1.down c_78_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_8_0 : PLift (cut 79 8 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_8_1 : PLift (rest 79 8 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_8 : Rows 79 8 9 := single (bind c_79_8_0.down c_79_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_21_0 : PLift (cut 79 21 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_21_1 : PLift (rest 79 21 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_21 : Rows 79 21 22 := single (bind c_79_21_0.down c_79_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_51_0 : PLift (cut 79 51 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_51_1 : PLift (rest 79 51 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_51 : Rows 79 51 52 := single (bind c_79_51_0.down c_79_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_35_0 : PLift (cut 80 35 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_35_1 : PLift (rest 80 35 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_35 : Rows 80 35 36 := single (bind c_80_35_0.down c_80_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_52_0 : PLift (cut 80 52 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_52_1 : PLift (rest 80 52 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_52 : Rows 80 52 53 := single (bind c_80_52_0.down c_80_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_55_0 : PLift (cut 80 55 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_55_1 : PLift (rest 80 55 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_55 : Rows 80 55 56 := single (bind c_80_55_0.down c_80_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_10_0 : PLift (cut 81 10 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_10_1 : PLift (cut 81 10 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_10_2 : PLift (cut 81 10 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_10_3 : PLift (cut 81 10 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_10_4 : PLift (cut 81 10 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_10_5 : PLift (rest 81 10 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_10 : Rows 81 10 11 := single (bind c_81_10_0.down (bind c_81_10_1.down (bind c_81_10_2.down (bind c_81_10_3.down (bind c_81_10_4.down c_81_10_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_16_0 : PLift (cut 81 16 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_16_1 : PLift (cut 81 16 8 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_16_2 : PLift (rest 81 16 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_16 : Rows 81 16 17 := single (bind c_81_16_0.down (bind c_81_16_1.down c_81_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_21_0 : PLift (cut 81 21 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_21_1 : PLift (cut 81 21 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_21_2 : PLift (cut 81 21 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_21_3 : PLift (cut 81 21 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_21_4 : PLift (rest 81 21 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_21 : Rows 81 21 22 := single (bind c_81_21_0.down (bind c_81_21_1.down (bind c_81_21_2.down (bind c_81_21_3.down c_81_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_43 : PLift (many 81 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_81_43 : Rows 81 43 44 := block c_81_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_28 : PLift (many 82 28 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_28 : Rows 82 28 30 := block c_82_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_7_0 : PLift (cut 83 7 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_7_1 : PLift (cut 83 7 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_7_2 : PLift (cut 83 7 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_7_3 : PLift (cut 83 7 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_7_4 : PLift (cut 83 7 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_7_5 : PLift (rest 83 7 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_7 : Rows 83 7 8 := single (bind c_83_7_0.down (bind c_83_7_1.down (bind c_83_7_2.down (bind c_83_7_3.down (bind c_83_7_4.down c_83_7_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_19_0 : PLift (cut 83 19 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_19_1 : PLift (cut 83 19 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_19_2 : PLift (cut 83 19 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_19_3 : PLift (cut 83 19 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_19_4 : PLift (rest 83 19 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_19 : Rows 83 19 20 := single (bind c_83_19_0.down (bind c_83_19_1.down (bind c_83_19_2.down (bind c_83_19_3.down c_83_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_31_0 : PLift (cut 83 31 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_31_1 : PLift (rest 83 31 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_31 : Rows 83 31 32 := single (bind c_83_31_0.down c_83_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_32_0 : PLift (cut 83 32 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_32_1 : PLift (rest 83 32 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_32 : Rows 83 32 33 := single (bind c_83_32_0.down c_83_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_2_0 : PLift (cut 84 2 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_2_1 : PLift (cut 84 2 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_2_2 : PLift (cut 84 2 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_2_3 : PLift (rest 84 2 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_2 : Rows 84 2 3 := single (bind c_84_2_0.down (bind c_84_2_1.down (bind c_84_2_2.down c_84_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_18_0 : PLift (cut 84 18 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_18_1 : PLift (rest 84 18 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_18 : Rows 84 18 19 := single (bind c_84_18_0.down c_84_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_56_0 : PLift (cut 84 56 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_56_1 : PLift (cut 84 56 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_56_2 : PLift (rest 84 56 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_56 : Rows 84 56 57 := single (bind c_84_56_0.down (bind c_84_56_1.down c_84_56_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_1 : PLift (many 85 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_1 : Rows 85 1 2 := block c_85_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_6 : PLift (many 85 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_6 : Rows 85 6 7 := block c_85_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_0 : PLift (cut 85 25 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_1 : PLift (cut 85 25 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_2 : PLift (cut 85 25 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_3 : PLift (cut 85 25 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_4 : PLift (cut 85 25 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_5 : PLift (cut 85 25 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_6 : PLift (cut 85 25 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_7 : PLift (cut 85 25 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_8 : PLift (cut 85 25 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_25_9 : PLift (rest 85 25 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_25 : Rows 85 25 26 := single (bind c_85_25_0.down (bind c_85_25_1.down (bind c_85_25_2.down (bind c_85_25_3.down (bind c_85_25_4.down (bind c_85_25_5.down (bind c_85_25_6.down (bind c_85_25_7.down (bind c_85_25_8.down c_85_25_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_35 : PLift (many 85 35 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_35 : Rows 85 35 38 := block c_85_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_49_0 : PLift (cut 85 49 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_49_1 : PLift (rest 85 49 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_49 : Rows 85 49 50 := single (bind c_85_49_0.down c_85_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_5_0 : PLift (cut 86 5 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_5_1 : PLift (cut 86 5 4 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_5_2 : PLift (rest 86 5 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_5 : Rows 86 5 6 := single (bind c_86_5_0.down (bind c_86_5_1.down c_86_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_24 : PLift (many 86 24 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_24 : Rows 86 24 25 := block c_86_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_29 : PLift (many 86 29 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_29 : Rows 86 29 31 := block c_86_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_42 : PLift (many 86 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_42 : Rows 86 42 43 := block c_86_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_48_0 : PLift (cut 86 48 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_48_1 : PLift (cut 86 48 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_48_2 : PLift (rest 86 48 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_48 : Rows 86 48 49 := single (bind c_86_48_0.down (bind c_86_48_1.down c_86_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_59 : PLift (many 86 59 31 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_59 : Rows 86 59 90 := block c_86_59.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_20_0 : PLift (cut 87 20 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_20_1 : PLift (cut 87 20 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_20_2 : PLift (rest 87 20 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_20 : Rows 87 20 21 := single (bind c_87_20_0.down (bind c_87_20_1.down c_87_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_21_0 : PLift (cut 87 21 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_21_1 : PLift (cut 87 21 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_21_2 : PLift (rest 87 21 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_21 : Rows 87 21 22 := single (bind c_87_21_0.down (bind c_87_21_1.down c_87_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_25_0 : PLift (cut 87 25 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_25_1 : PLift (cut 87 25 6 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_25_2 : PLift (cut 87 25 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_25_3 : PLift (rest 87 25 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_25 : Rows 87 25 26 := single (bind c_87_25_0.down (bind c_87_25_1.down (bind c_87_25_2.down c_87_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_35_0 : PLift (cut 87 35 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_35_1 : PLift (rest 87 35 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_35 : Rows 87 35 36 := single (bind c_87_35_0.down c_87_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_40 : PLift (many 87 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_40 : Rows 87 40 41 := block c_87_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_44 : PLift (many 87 44 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_44 : Rows 87 44 46 := block c_87_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_48_0 : PLift (cut 87 48 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_48_1 : PLift (cut 87 48 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_48_2 : PLift (rest 87 48 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_48 : Rows 87 48 49 := single (bind c_87_48_0.down (bind c_87_48_1.down c_87_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_49 : PLift (many 87 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_49 : Rows 87 49 50 := block c_87_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_51 : PLift (many 87 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_51 : Rows 87 51 52 := block c_87_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_58 : PLift (many 87 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_58 : Rows 87 58 59 := block c_87_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_6 : PLift (many 88 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_88_6 : Rows 88 6 7 := block c_88_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_9_0 : PLift (cut 88 9 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_9_1 : PLift (rest 88 9 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_9 : Rows 88 9 10 := single (bind c_88_9_0.down c_88_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_48_0 : PLift (cut 88 48 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_48_1 : PLift (cut 88 48 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_48_2 : PLift (rest 88 48 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_48 : Rows 88 48 49 := single (bind c_88_48_0.down (bind c_88_48_1.down c_88_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_55_0 : PLift (cut 88 55 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_55_1 : PLift (rest 88 55 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_55 : Rows 88 55 56 := single (bind c_88_55_0.down c_88_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_59_0 : PLift (cut 88 59 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_59_1 : PLift (rest 88 59 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_59 : Rows 88 59 60 := single (bind c_88_59_0.down c_88_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_62 : PLift (many 88 62 33 = true) := ⟨batched (by decide +kernel)⟩
theorem r_88_62 : Rows 88 62 95 := block c_88_62.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_2_0 : PLift (cut 89 2 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_2_1 : PLift (rest 89 2 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_2 : Rows 89 2 3 := single (bind c_89_2_0.down c_89_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_9_0 : PLift (cut 89 9 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_9_1 : PLift (rest 89 9 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_9 : Rows 89 9 10 := single (bind c_89_9_0.down c_89_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_16_0 : PLift (cut 89 16 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_16_1 : PLift (cut 89 16 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_16_2 : PLift (cut 89 16 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_16_3 : PLift (cut 89 16 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_16_4 : PLift (rest 89 16 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_16 : Rows 89 16 17 := single (bind c_89_16_0.down (bind c_89_16_1.down (bind c_89_16_2.down (bind c_89_16_3.down c_89_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_24_0 : PLift (cut 89 24 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_24_1 : PLift (cut 89 24 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_24_2 : PLift (cut 89 24 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_24_3 : PLift (cut 89 24 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_24_4 : PLift (rest 89 24 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_24 : Rows 89 24 25 := single (bind c_89_24_0.down (bind c_89_24_1.down (bind c_89_24_2.down (bind c_89_24_3.down c_89_24_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_31_0 : PLift (cut 89 31 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_31_1 : PLift (cut 89 31 3 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_31_2 : PLift (cut 89 31 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_31_3 : PLift (cut 89 31 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_31_4 : PLift (cut 89 31 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_31_5 : PLift (cut 89 31 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_31_6 : PLift (rest 89 31 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_31 : Rows 89 31 32 := single (bind c_89_31_0.down (bind c_89_31_1.down (bind c_89_31_2.down (bind c_89_31_3.down (bind c_89_31_4.down (bind c_89_31_5.down c_89_31_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_32_0 : PLift (cut 89 32 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_32_1 : PLift (cut 89 32 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_32_2 : PLift (cut 89 32 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_32_3 : PLift (cut 89 32 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_32_4 : PLift (cut 89 32 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_32_5 : PLift (rest 89 32 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_32 : Rows 89 32 33 := single (bind c_89_32_0.down (bind c_89_32_1.down (bind c_89_32_2.down (bind c_89_32_3.down (bind c_89_32_4.down c_89_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_38 : PLift (many 89 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_89_38 : Rows 89 38 39 := block c_89_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_48_0 : PLift (cut 89 48 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_48_1 : PLift (rest 89 48 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_48 : Rows 89 48 49 := single (bind c_89_48_0.down c_89_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_54_0 : PLift (cut 89 54 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_54_1 : PLift (rest 89 54 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_54 : Rows 89 54 55 := single (bind c_89_54_0.down c_89_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_57_0 : PLift (cut 89 57 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_57_1 : PLift (cut 89 57 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_57_2 : PLift (rest 89 57 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_57 : Rows 89 57 58 := single (bind c_89_57_0.down (bind c_89_57_1.down c_89_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_60_0 : PLift (cut 89 60 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_60_1 : PLift (rest 89 60 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_60 : Rows 89 60 61 := single (bind c_89_60_0.down c_89_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_67_0 : PLift (cut 89 67 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_67_1 : PLift (rest 89 67 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_67 : Rows 89 67 68 := single (bind c_89_67_0.down c_89_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_3_0 : PLift (cut 90 3 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_3_1 : PLift (rest 90 3 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_3 : Rows 90 3 4 := single (bind c_90_3_0.down c_90_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_29 : PLift (many 90 29 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_90_29 : Rows 90 29 31 := block c_90_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_33 : PLift (many 90 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_90_33 : Rows 90 33 34 := block c_90_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_35 : PLift (many 90 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_90_35 : Rows 90 35 36 := block c_90_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_10_0 : PLift (cut 91 10 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_10_1 : PLift (cut 91 10 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_10_2 : PLift (cut 91 10 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_10_3 : PLift (rest 91 10 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_10 : Rows 91 10 11 := single (bind c_91_10_0.down (bind c_91_10_1.down (bind c_91_10_2.down c_91_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_13_0 : PLift (cut 91 13 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_13_1 : PLift (cut 91 13 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_13_2 : PLift (rest 91 13 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_13 : Rows 91 13 14 := single (bind c_91_13_0.down (bind c_91_13_1.down c_91_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_33 : PLift (many 91 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_33 : Rows 91 33 34 := block c_91_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_46_0 : PLift (cut 91 46 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_46_1 : PLift (rest 91 46 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_46 : Rows 91 46 47 := single (bind c_91_46_0.down c_91_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_5 : PLift (many 92 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_92_5 : Rows 92 5 6 := block c_92_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_27_0 : PLift (cut 92 27 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_27_1 : PLift (cut 92 27 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_27_2 : PLift (cut 92 27 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_27_3 : PLift (cut 92 27 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_27_4 : PLift (cut 92 27 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_27_5 : PLift (cut 92 27 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_27_6 : PLift (rest 92 27 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_27 : Rows 92 27 28 := single (bind c_92_27_0.down (bind c_92_27_1.down (bind c_92_27_2.down (bind c_92_27_3.down (bind c_92_27_4.down (bind c_92_27_5.down c_92_27_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_30_0 : PLift (cut 92 30 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_30_1 : PLift (rest 92 30 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_30 : Rows 92 30 31 := single (bind c_92_30_0.down c_92_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_26_0 : PLift (cut 93 26 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_26_1 : PLift (cut 93 26 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_26_2 : PLift (cut 93 26 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_26_3 : PLift (cut 93 26 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_26_4 : PLift (rest 93 26 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_26 : Rows 93 26 27 := single (bind c_93_26_0.down (bind c_93_26_1.down (bind c_93_26_2.down (bind c_93_26_3.down c_93_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_50 : PLift (many 93 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_50 : Rows 93 50 51 := block c_93_50.down

end KThree.SupportBatch3
