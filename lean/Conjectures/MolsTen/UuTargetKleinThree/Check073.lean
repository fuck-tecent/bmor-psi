import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_6_0 : PLift (cut 69 6 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_6_1 : PLift (cut 69 6 12 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_6_2 : PLift (rest 69 6 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_6 : Rows 69 6 7 := single (bind c_69_6_0.down (bind c_69_6_1.down c_69_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_13_0 : PLift (cut 69 13 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_13_1 : PLift (cut 69 13 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_13_2 : PLift (rest 69 13 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_13 : Rows 69 13 14 := single (bind c_69_13_0.down (bind c_69_13_1.down c_69_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_23_0 : PLift (cut 69 23 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_23_1 : PLift (cut 69 23 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_23_2 : PLift (cut 69 23 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_23_3 : PLift (rest 69 23 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_23 : Rows 69 23 24 := single (bind c_69_23_0.down (bind c_69_23_1.down (bind c_69_23_2.down c_69_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_43 : PLift (many 69 43 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_69_43 : Rows 69 43 45 := block c_69_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_110 : PLift (many 69 110 34 = true) := ⟨batched (by decide +kernel)⟩
theorem r_69_110 : Rows 69 110 144 := block c_69_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_11_0 : PLift (cut 70 11 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_11_1 : PLift (rest 70 11 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_11 : Rows 70 11 12 := single (bind c_70_11_0.down c_70_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_27_0 : PLift (cut 70 27 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_27_1 : PLift (cut 70 27 16 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_27_2 : PLift (cut 70 27 34 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_27_3 : PLift (rest 70 27 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_27 : Rows 70 27 28 := single (bind c_70_27_0.down (bind c_70_27_1.down (bind c_70_27_2.down c_70_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_38_0 : PLift (cut 70 38 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_38_1 : PLift (cut 70 38 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_38_2 : PLift (rest 70 38 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_38 : Rows 70 38 39 := single (bind c_70_38_0.down (bind c_70_38_1.down c_70_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_52_0 : PLift (cut 70 52 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_52_1 : PLift (cut 70 52 7 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_52_2 : PLift (rest 70 52 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_52 : Rows 70 52 53 := single (bind c_70_52_0.down (bind c_70_52_1.down c_70_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_53_0 : PLift (cut 70 53 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_53_1 : PLift (rest 70 53 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_53 : Rows 70 53 54 := single (bind c_70_53_0.down c_70_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_58_0 : PLift (cut 70 58 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_58_1 : PLift (rest 70 58 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_58 : Rows 70 58 59 := single (bind c_70_58_0.down c_70_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_75 : PLift (many 70 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_70_75 : Rows 70 75 76 := block c_70_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_111 : PLift (many 70 111 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_70_111 : Rows 70 111 150 := block c_70_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_30_0 : PLift (cut 71 30 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_30_1 : PLift (cut 71 30 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_30_2 : PLift (cut 71 30 27 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_30_3 : PLift (rest 71 30 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_30 : Rows 71 30 31 := single (bind c_71_30_0.down (bind c_71_30_1.down (bind c_71_30_2.down c_71_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_42 : PLift (many 71 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_42 : Rows 71 42 43 := block c_71_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_46_0 : PLift (cut 71 46 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_46_1 : PLift (rest 71 46 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_46 : Rows 71 46 47 := single (bind c_71_46_0.down c_71_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_75_0 : PLift (cut 71 75 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_75_1 : PLift (cut 71 75 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_75_2 : PLift (rest 71 75 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_75 : Rows 71 75 76 := single (bind c_71_75_0.down (bind c_71_75_1.down c_71_75_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_105 : PLift (many 71 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_105 : Rows 71 105 106 := block c_71_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_108 : PLift (many 71 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_108 : Rows 71 108 109 := block c_71_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_8 : PLift (many 72 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_72_8 : Rows 72 8 9 := block c_72_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_12_0 : PLift (cut 72 12 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_12_1 : PLift (cut 72 12 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_12_2 : PLift (cut 72 12 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_12_3 : PLift (rest 72 12 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_12 : Rows 72 12 13 := single (bind c_72_12_0.down (bind c_72_12_1.down (bind c_72_12_2.down c_72_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_20_0 : PLift (cut 72 20 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_20_1 : PLift (cut 72 20 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_20_2 : PLift (cut 72 20 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_20_3 : PLift (rest 72 20 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_20 : Rows 72 20 21 := single (bind c_72_20_0.down (bind c_72_20_1.down (bind c_72_20_2.down c_72_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_29 : PLift (many 73 29 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_73_29 : Rows 73 29 32 := block c_73_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_17_0 : PLift (cut 74 17 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_17_1 : PLift (rest 74 17 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_17 : Rows 74 17 18 := single (bind c_74_17_0.down c_74_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_29_0 : PLift (cut 74 29 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_29_1 : PLift (rest 74 29 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_29 : Rows 74 29 30 := single (bind c_74_29_0.down c_74_29_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_8_0 : PLift (cut 75 8 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_8_1 : PLift (rest 75 8 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_8 : Rows 75 8 9 := single (bind c_75_8_0.down c_75_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_9_0 : PLift (cut 75 9 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_9_1 : PLift (rest 75 9 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_9 : Rows 75 9 10 := single (bind c_75_9_0.down c_75_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_6_0 : PLift (cut 76 6 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_6_1 : PLift (cut 76 6 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_6_2 : PLift (rest 76 6 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_6 : Rows 76 6 7 := single (bind c_76_6_0.down (bind c_76_6_1.down c_76_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_19 : PLift (many 76 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_76_19 : Rows 76 19 20 := block c_76_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_27 : PLift (many 77 27 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_27 : Rows 77 27 29 := block c_77_27.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_50 : PLift (many 77 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_50 : Rows 77 50 51 := block c_77_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_55 : PLift (many 77 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_55 : Rows 77 55 56 := block c_77_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_20_0 : PLift (cut 78 20 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_20_1 : PLift (rest 78 20 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_20 : Rows 78 20 21 := single (bind c_78_20_0.down c_78_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_22_0 : PLift (cut 78 22 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_22_1 : PLift (cut 78 22 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_22_2 : PLift (rest 78 22 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_22 : Rows 78 22 23 := single (bind c_78_22_0.down (bind c_78_22_1.down c_78_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_44 : PLift (many 78 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_78_44 : Rows 78 44 45 := block c_78_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_59_0 : PLift (cut 78 59 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_59_1 : PLift (rest 78 59 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_59 : Rows 78 59 60 := single (bind c_78_59_0.down c_78_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_2 : PLift (many 79 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_2 : Rows 79 2 3 := block c_79_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_17_0 : PLift (cut 79 17 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_17_1 : PLift (cut 79 17 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_17_2 : PLift (cut 79 17 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_17_3 : PLift (cut 79 17 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_17_4 : PLift (cut 79 17 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_17_5 : PLift (cut 79 17 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_17_6 : PLift (rest 79 17 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_17 : Rows 79 17 18 := single (bind c_79_17_0.down (bind c_79_17_1.down (bind c_79_17_2.down (bind c_79_17_3.down (bind c_79_17_4.down (bind c_79_17_5.down c_79_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_18_0 : PLift (cut 79 18 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_18_1 : PLift (cut 79 18 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_18_2 : PLift (cut 79 18 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_18_3 : PLift (rest 79 18 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_18 : Rows 79 18 19 := single (bind c_79_18_0.down (bind c_79_18_1.down (bind c_79_18_2.down c_79_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_33 : PLift (many 79 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_33 : Rows 79 33 34 := block c_79_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_39 : PLift (many 79 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_39 : Rows 79 39 40 := block c_79_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_43_0 : PLift (cut 79 43 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_43_1 : PLift (rest 79 43 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_43 : Rows 79 43 44 := single (bind c_79_43_0.down c_79_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_49 : PLift (many 79 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_49 : Rows 79 49 50 := block c_79_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_13_0 : PLift (cut 80 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_13_1 : PLift (cut 80 13 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_13_2 : PLift (cut 80 13 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_13_3 : PLift (cut 80 13 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_13_4 : PLift (rest 80 13 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_13 : Rows 80 13 14 := single (bind c_80_13_0.down (bind c_80_13_1.down (bind c_80_13_2.down (bind c_80_13_3.down c_80_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_18_0 : PLift (cut 80 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_18_1 : PLift (cut 80 18 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_18_2 : PLift (cut 80 18 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_18_3 : PLift (cut 80 18 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_18_4 : PLift (rest 80 18 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_18 : Rows 80 18 19 := single (bind c_80_18_0.down (bind c_80_18_1.down (bind c_80_18_2.down (bind c_80_18_3.down c_80_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_19_0 : PLift (cut 80 19 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_19_1 : PLift (cut 80 19 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_19_2 : PLift (cut 80 19 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_19_3 : PLift (cut 80 19 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_19_4 : PLift (rest 80 19 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_19 : Rows 80 19 20 := single (bind c_80_19_0.down (bind c_80_19_1.down (bind c_80_19_2.down (bind c_80_19_3.down c_80_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_32_0 : PLift (cut 80 32 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_32_1 : PLift (cut 80 32 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_32_2 : PLift (cut 80 32 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_32_3 : PLift (rest 80 32 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_32 : Rows 80 32 33 := single (bind c_80_32_0.down (bind c_80_32_1.down (bind c_80_32_2.down c_80_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_37_0 : PLift (cut 80 37 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_37_1 : PLift (cut 80 37 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_37_2 : PLift (rest 80 37 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_37 : Rows 80 37 38 := single (bind c_80_37_0.down (bind c_80_37_1.down c_80_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_57_0 : PLift (cut 80 57 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_57_1 : PLift (cut 80 57 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_57_2 : PLift (cut 80 57 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_57_3 : PLift (rest 80 57 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_57 : Rows 80 57 58 := single (bind c_80_57_0.down (bind c_80_57_1.down (bind c_80_57_2.down c_80_57_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_7_0 : PLift (cut 81 7 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_7_1 : PLift (cut 81 7 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_7_2 : PLift (rest 81 7 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_7 : Rows 81 7 8 := single (bind c_81_7_0.down (bind c_81_7_1.down c_81_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_19_0 : PLift (cut 81 19 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_19_1 : PLift (cut 81 19 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_19_2 : PLift (rest 81 19 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_19 : Rows 81 19 20 := single (bind c_81_19_0.down (bind c_81_19_1.down c_81_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_22_0 : PLift (cut 81 22 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_22_1 : PLift (cut 81 22 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_22_2 : PLift (cut 81 22 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_22_3 : PLift (cut 81 22 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_22_4 : PLift (cut 81 22 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_22_5 : PLift (cut 81 22 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_22_6 : PLift (rest 81 22 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_22 : Rows 81 22 23 := single (bind c_81_22_0.down (bind c_81_22_1.down (bind c_81_22_2.down (bind c_81_22_3.down (bind c_81_22_4.down (bind c_81_22_5.down c_81_22_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_32 : PLift (many 81 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_81_32 : Rows 81 32 33 := block c_81_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_35_0 : PLift (cut 81 35 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_35_1 : PLift (rest 81 35 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_35 : Rows 81 35 36 := single (bind c_81_35_0.down c_81_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_44_0 : PLift (cut 81 44 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_44_1 : PLift (rest 81 44 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_44 : Rows 81 44 45 := single (bind c_81_44_0.down c_81_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_49_0 : PLift (cut 81 49 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_49_1 : PLift (rest 81 49 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_49 : Rows 81 49 50 := single (bind c_81_49_0.down c_81_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_6 : PLift (many 82 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_6 : Rows 82 6 7 := block c_82_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_12_0 : PLift (cut 82 12 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_12_1 : PLift (rest 82 12 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_12 : Rows 82 12 13 := single (bind c_82_12_0.down c_82_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_14_0 : PLift (cut 82 14 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_14_1 : PLift (cut 82 14 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_14_2 : PLift (cut 82 14 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_14_3 : PLift (rest 82 14 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_14 : Rows 82 14 15 := single (bind c_82_14_0.down (bind c_82_14_1.down (bind c_82_14_2.down c_82_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_36_0 : PLift (cut 82 36 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_36_1 : PLift (rest 82 36 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_36 : Rows 82 36 37 := single (bind c_82_36_0.down c_82_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_38 : PLift (many 82 38 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_38 : Rows 82 38 40 := block c_82_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_24_0 : PLift (cut 83 24 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_24_1 : PLift (rest 83 24 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_24 : Rows 83 24 25 := single (bind c_83_24_0.down c_83_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_55_0 : PLift (cut 83 55 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_55_1 : PLift (rest 83 55 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_55 : Rows 83 55 56 := single (bind c_83_55_0.down c_83_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_14 : PLift (many 84 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_84_14 : Rows 84 14 15 := block c_84_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_17_0 : PLift (cut 84 17 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_17_1 : PLift (cut 84 17 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_17_2 : PLift (rest 84 17 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_17 : Rows 84 17 18 := single (bind c_84_17_0.down (bind c_84_17_1.down c_84_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_33 : PLift (many 84 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_84_33 : Rows 84 33 34 := block c_84_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_35 : PLift (many 84 35 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_84_35 : Rows 84 35 37 := block c_84_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_58_0 : PLift (cut 84 58 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_58_1 : PLift (rest 84 58 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_58 : Rows 84 58 59 := single (bind c_84_58_0.down c_84_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_2_0 : PLift (cut 85 2 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_2_1 : PLift (rest 85 2 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_2 : Rows 85 2 3 := single (bind c_85_2_0.down c_85_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_7_0 : PLift (cut 85 7 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_7_1 : PLift (cut 85 7 3 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_7_2 : PLift (rest 85 7 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_7 : Rows 85 7 8 := single (bind c_85_7_0.down (bind c_85_7_1.down c_85_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_28_0 : PLift (cut 85 28 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_28_1 : PLift (cut 85 28 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_28_2 : PLift (cut 85 28 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_28_3 : PLift (cut 85 28 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_28_4 : PLift (rest 85 28 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_28 : Rows 85 28 29 := single (bind c_85_28_0.down (bind c_85_28_1.down (bind c_85_28_2.down (bind c_85_28_3.down c_85_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_33 : PLift (many 85 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_33 : Rows 85 33 34 := block c_85_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_43_0 : PLift (cut 85 43 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_43_1 : PLift (cut 85 43 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_43_2 : PLift (cut 85 43 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_43_3 : PLift (cut 85 43 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_43_4 : PLift (rest 85 43 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_43 : Rows 85 43 44 := single (bind c_85_43_0.down (bind c_85_43_1.down (bind c_85_43_2.down (bind c_85_43_3.down c_85_43_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_0 : PLift (cut 86 9 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_1 : PLift (cut 86 9 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_2 : PLift (cut 86 9 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_3 : PLift (cut 86 9 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_4 : PLift (cut 86 9 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_5 : PLift (cut 86 9 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_6 : PLift (cut 86 9 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_9_7 : PLift (rest 86 9 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_9 : Rows 86 9 10 := single (bind c_86_9_0.down (bind c_86_9_1.down (bind c_86_9_2.down (bind c_86_9_3.down (bind c_86_9_4.down (bind c_86_9_5.down (bind c_86_9_6.down c_86_9_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_17 : PLift (many 86 17 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_17 : Rows 86 17 18 := block c_86_17.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_46_0 : PLift (cut 86 46 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_46_1 : PLift (cut 86 46 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_46_2 : PLift (cut 86 46 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_46_3 : PLift (rest 86 46 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_46 : Rows 86 46 47 := single (bind c_86_46_0.down (bind c_86_46_1.down (bind c_86_46_2.down c_86_46_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_54 : PLift (many 86 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_54 : Rows 86 54 55 := block c_86_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_0_0 : PLift (cut 87 0 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_0_1 : PLift (rest 87 0 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_0 : Rows 87 0 1 := single (bind c_87_0_0.down c_87_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_5_0 : PLift (cut 87 5 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_5_1 : PLift (rest 87 5 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_5 : Rows 87 5 6 := single (bind c_87_5_0.down c_87_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_7_0 : PLift (cut 87 7 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_7_1 : PLift (rest 87 7 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_7 : Rows 87 7 8 := single (bind c_87_7_0.down c_87_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_8_0 : PLift (cut 87 8 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_8_1 : PLift (rest 87 8 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_8 : Rows 87 8 9 := single (bind c_87_8_0.down c_87_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_12_0 : PLift (cut 87 12 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_12_1 : PLift (cut 87 12 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_12_2 : PLift (cut 87 12 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_12_3 : PLift (cut 87 12 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_12_4 : PLift (rest 87 12 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_12 : Rows 87 12 13 := single (bind c_87_12_0.down (bind c_87_12_1.down (bind c_87_12_2.down (bind c_87_12_3.down c_87_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_13_0 : PLift (cut 87 13 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_13_1 : PLift (cut 87 13 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_13_2 : PLift (rest 87 13 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_13 : Rows 87 13 14 := single (bind c_87_13_0.down (bind c_87_13_1.down c_87_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_36 : PLift (many 87 36 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_36 : Rows 87 36 38 := block c_87_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_33 : PLift (many 88 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_88_33 : Rows 88 33 34 := block c_88_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_13_0 : PLift (cut 89 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_13_1 : PLift (cut 89 13 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_13_2 : PLift (cut 89 13 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_13_3 : PLift (cut 89 13 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_13_4 : PLift (rest 89 13 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_13 : Rows 89 13 14 := single (bind c_89_13_0.down (bind c_89_13_1.down (bind c_89_13_2.down (bind c_89_13_3.down c_89_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_18_0 : PLift (cut 89 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_18_1 : PLift (cut 89 18 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_18_2 : PLift (rest 89 18 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_18 : Rows 89 18 19 := single (bind c_89_18_0.down (bind c_89_18_1.down c_89_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_33 : PLift (many 89 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_89_33 : Rows 89 33 34 := block c_89_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_61_0 : PLift (cut 89 61 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_61_1 : PLift (rest 89 61 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_61 : Rows 89 61 62 := single (bind c_89_61_0.down c_89_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_64_0 : PLift (cut 89 64 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_64_1 : PLift (rest 89 64 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_64 : Rows 89 64 65 := single (bind c_89_64_0.down c_89_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_66_0 : PLift (cut 89 66 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_66_1 : PLift (cut 89 66 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_66_2 : PLift (rest 89 66 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_66 : Rows 89 66 67 := single (bind c_89_66_0.down (bind c_89_66_1.down c_89_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_68 : PLift (many 89 68 28 = true) := ⟨batched (by decide +kernel)⟩
theorem r_89_68 : Rows 89 68 96 := block c_89_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_7_0 : PLift (cut 90 7 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_7_1 : PLift (cut 90 7 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_7_2 : PLift (cut 90 7 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_7_3 : PLift (rest 90 7 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_7 : Rows 90 7 8 := single (bind c_90_7_0.down (bind c_90_7_1.down (bind c_90_7_2.down c_90_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_26_0 : PLift (cut 90 26 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_26_1 : PLift (rest 90 26 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_26 : Rows 90 26 27 := single (bind c_90_26_0.down c_90_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_39_0 : PLift (cut 90 39 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_39_1 : PLift (cut 90 39 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_39_2 : PLift (cut 90 39 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_39_3 : PLift (rest 90 39 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_39 : Rows 90 39 40 := single (bind c_90_39_0.down (bind c_90_39_1.down (bind c_90_39_2.down c_90_39_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_12_0 : PLift (cut 91 12 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_12_1 : PLift (cut 91 12 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_12_2 : PLift (cut 91 12 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_12_3 : PLift (rest 91 12 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_12 : Rows 91 12 13 := single (bind c_91_12_0.down (bind c_91_12_1.down (bind c_91_12_2.down c_91_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_28_0 : PLift (cut 91 28 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_28_1 : PLift (rest 91 28 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_28 : Rows 91 28 29 := single (bind c_91_28_0.down c_91_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_34 : PLift (many 91 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_34 : Rows 91 34 35 := block c_91_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_55 : PLift (many 91 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_55 : Rows 91 55 56 := block c_91_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_61_0 : PLift (cut 91 61 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_61_1 : PLift (rest 91 61 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_61 : Rows 91 61 62 := single (bind c_91_61_0.down c_91_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_0_0 : PLift (cut 92 0 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_0_1 : PLift (rest 92 0 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_0 : Rows 92 0 1 := single (bind c_92_0_0.down c_92_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_2_0 : PLift (cut 92 2 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_2_1 : PLift (cut 92 2 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_2_2 : PLift (cut 92 2 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_2_3 : PLift (rest 92 2 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_2 : Rows 92 2 3 := single (bind c_92_2_0.down (bind c_92_2_1.down (bind c_92_2_2.down c_92_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_25_0 : PLift (cut 92 25 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_25_1 : PLift (cut 92 25 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_25_2 : PLift (cut 92 25 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_25_3 : PLift (cut 92 25 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_25_4 : PLift (cut 92 25 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_25_5 : PLift (cut 92 25 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_25_6 : PLift (rest 92 25 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_25 : Rows 92 25 26 := single (bind c_92_25_0.down (bind c_92_25_1.down (bind c_92_25_2.down (bind c_92_25_3.down (bind c_92_25_4.down (bind c_92_25_5.down c_92_25_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_35_0 : PLift (cut 92 35 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_35_1 : PLift (rest 92 35 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_35 : Rows 92 35 36 := single (bind c_92_35_0.down c_92_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_9_0 : PLift (cut 93 9 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_9_1 : PLift (cut 93 9 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_9_2 : PLift (cut 93 9 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_9_3 : PLift (cut 93 9 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_9_4 : PLift (rest 93 9 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_9 : Rows 93 9 10 := single (bind c_93_9_0.down (bind c_93_9_1.down (bind c_93_9_2.down (bind c_93_9_3.down c_93_9_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_0 : PLift (cut 93 10 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_1 : PLift (cut 93 10 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_2 : PLift (cut 93 10 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_3 : PLift (cut 93 10 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_4 : PLift (cut 93 10 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_5 : PLift (cut 93 10 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_6 : PLift (cut 93 10 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_10_7 : PLift (rest 93 10 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_10 : Rows 93 10 11 := single (bind c_93_10_0.down (bind c_93_10_1.down (bind c_93_10_2.down (bind c_93_10_3.down (bind c_93_10_4.down (bind c_93_10_5.down (bind c_93_10_6.down c_93_10_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_19 : PLift (many 93 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_19 : Rows 93 19 20 := block c_93_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_27 : PLift (many 93 27 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_27 : Rows 93 27 29 := block c_93_27.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_46 : PLift (many 93 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_46 : Rows 93 46 47 := block c_93_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_57_0 : PLift (cut 93 57 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_57_1 : PLift (cut 93 57 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_57_2 : PLift (rest 93 57 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_57 : Rows 93 57 58 := single (bind c_93_57_0.down (bind c_93_57_1.down c_93_57_2.down))

end KThree.SupportBatch3
