import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_28_0 : PLift (cut 69 28 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_28_1 : PLift (rest 69 28 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_28 : Rows 69 28 29 := single (bind c_69_28_0.down c_69_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_30_0 : PLift (cut 69 30 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_30_1 : PLift (cut 69 30 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_30_2 : PLift (cut 69 30 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_30_3 : PLift (cut 69 30 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_30_4 : PLift (rest 69 30 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_30 : Rows 69 30 31 := single (bind c_69_30_0.down (bind c_69_30_1.down (bind c_69_30_2.down (bind c_69_30_3.down c_69_30_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_36_0 : PLift (cut 69 36 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_36_1 : PLift (cut 69 36 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_36_2 : PLift (cut 69 36 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_36_3 : PLift (rest 69 36 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_36 : Rows 69 36 37 := single (bind c_69_36_0.down (bind c_69_36_1.down (bind c_69_36_2.down c_69_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_50 : PLift (many 69 50 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_69_50 : Rows 69 50 52 := block c_69_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_54 : PLift (many 69 54 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_69_54 : Rows 69 54 56 := block c_69_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_66_0 : PLift (cut 69 66 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_66_1 : PLift (cut 69 66 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_66_2 : PLift (rest 69 66 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_66 : Rows 69 66 67 := single (bind c_69_66_0.down (bind c_69_66_1.down c_69_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_4_0 : PLift (cut 70 4 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_4_1 : PLift (rest 70 4 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_4 : Rows 70 4 5 := single (bind c_70_4_0.down c_70_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_5_0 : PLift (cut 70 5 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_5_1 : PLift (cut 70 5 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_5_2 : PLift (rest 70 5 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_5 : Rows 70 5 6 := single (bind c_70_5_0.down (bind c_70_5_1.down c_70_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_40_0 : PLift (cut 70 40 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_40_1 : PLift (rest 70 40 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_40 : Rows 70 40 41 := single (bind c_70_40_0.down c_70_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_94_0 : PLift (cut 70 94 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_94_1 : PLift (rest 70 94 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_94 : Rows 70 94 95 := single (bind c_70_94_0.down c_70_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_97_0 : PLift (cut 70 97 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_97_1 : PLift (rest 70 97 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_97 : Rows 70 97 98 := single (bind c_70_97_0.down c_70_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_24_0 : PLift (cut 71 24 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_24_1 : PLift (cut 71 24 33 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_24_2 : PLift (rest 71 24 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_24 : Rows 71 24 25 := single (bind c_71_24_0.down (bind c_71_24_1.down c_71_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_40 : PLift (many 71 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_40 : Rows 71 40 41 := block c_71_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_91_0 : PLift (cut 71 91 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_91_1 : PLift (rest 71 91 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_91 : Rows 71 91 92 := single (bind c_71_91_0.down c_71_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_92 : PLift (many 71 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_92 : Rows 71 92 93 := block c_71_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_110 : PLift (many 71 110 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_110 : Rows 71 110 111 := block c_71_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_111 : PLift (many 71 111 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_111 : Rows 71 111 112 := block c_71_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_114_0 : PLift (cut 71 114 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_114_1 : PLift (cut 71 114 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_114_2 : PLift (rest 71 114 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_114 : Rows 71 114 115 := single (bind c_71_114_0.down (bind c_71_114_1.down c_71_114_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_6_0 : PLift (cut 72 6 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_6_1 : PLift (rest 72 6 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_6 : Rows 72 6 7 := single (bind c_72_6_0.down c_72_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_28_0 : PLift (cut 72 28 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_28_1 : PLift (rest 72 28 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_28 : Rows 72 28 29 := single (bind c_72_28_0.down c_72_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_9 : PLift (many 73 9 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_73_9 : Rows 73 9 11 := block c_73_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_21 : PLift (many 73 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_73_21 : Rows 73 21 22 := block c_73_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_28 : PLift (many 73 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_73_28 : Rows 73 28 29 := block c_73_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_1_0 : PLift (cut 74 1 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_1_1 : PLift (cut 74 1 6 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_1_2 : PLift (rest 74 1 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_1 : Rows 74 1 2 := single (bind c_74_1_0.down (bind c_74_1_1.down c_74_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_6_0 : PLift (cut 74 6 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_6_1 : PLift (cut 74 6 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_6_2 : PLift (rest 74 6 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_6 : Rows 74 6 7 := single (bind c_74_6_0.down (bind c_74_6_1.down c_74_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_21_0 : PLift (cut 74 21 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_21_1 : PLift (cut 74 21 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_21_2 : PLift (rest 74 21 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_21 : Rows 74 21 22 := single (bind c_74_21_0.down (bind c_74_21_1.down c_74_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_50 : PLift (many 74 50 43 = true) := ⟨batched (by decide +kernel)⟩
theorem r_74_50 : Rows 74 50 93 := block c_74_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_2_0 : PLift (cut 75 2 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_2_1 : PLift (rest 75 2 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_2 : Rows 75 2 3 := single (bind c_75_2_0.down c_75_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_7_0 : PLift (cut 75 7 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_7_1 : PLift (cut 75 7 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_7_2 : PLift (cut 75 7 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_7_3 : PLift (rest 75 7 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_7 : Rows 75 7 8 := single (bind c_75_7_0.down (bind c_75_7_1.down (bind c_75_7_2.down c_75_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_14_0 : PLift (cut 75 14 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_14_1 : PLift (cut 75 14 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_14_2 : PLift (cut 75 14 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_14_3 : PLift (cut 75 14 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_14_4 : PLift (cut 75 14 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_14_5 : PLift (cut 75 14 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_14_6 : PLift (rest 75 14 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_14 : Rows 75 14 15 := single (bind c_75_14_0.down (bind c_75_14_1.down (bind c_75_14_2.down (bind c_75_14_3.down (bind c_75_14_4.down (bind c_75_14_5.down c_75_14_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_19_0 : PLift (cut 75 19 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_19_1 : PLift (rest 75 19 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_19 : Rows 75 19 20 := single (bind c_75_19_0.down c_75_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_23 : PLift (many 75 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_23 : Rows 75 23 24 := block c_75_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_34 : PLift (many 75 34 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_34 : Rows 75 34 36 := block c_75_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_36 : PLift (many 75 36 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_36 : Rows 75 36 41 := block c_75_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_41 : PLift (many 75 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_41 : Rows 75 41 42 := block c_75_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_42 : PLift (many 75 42 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_42 : Rows 75 42 45 := block c_75_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_17 : PLift (many 76 17 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_76_17 : Rows 76 17 18 := block c_76_17.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_14_0 : PLift (cut 77 14 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_14_1 : PLift (rest 77 14 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_77_14 : Rows 77 14 15 := single (bind c_77_14_0.down c_77_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_21_0 : PLift (cut 77 21 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_21_1 : PLift (rest 77 21 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_77_21 : Rows 77 21 22 := single (bind c_77_21_0.down c_77_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_51 : PLift (many 77 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_51 : Rows 77 51 52 := block c_77_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_53 : PLift (many 77 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_53 : Rows 77 53 54 := block c_77_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_54_0 : PLift (cut 77 54 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_54_1 : PLift (rest 77 54 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_77_54 : Rows 77 54 55 := single (bind c_77_54_0.down c_77_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_48 : PLift (many 78 48 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_78_48 : Rows 78 48 50 := block c_78_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_31 : PLift (many 79 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_31 : Rows 79 31 32 := block c_79_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_55 : PLift (many 79 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_55 : Rows 79 55 56 := block c_79_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_56 : PLift (many 79 56 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_56 : Rows 79 56 57 := block c_79_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_16_0 : PLift (cut 80 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_16_1 : PLift (cut 80 16 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_16_2 : PLift (rest 80 16 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_16 : Rows 80 16 17 := single (bind c_80_16_0.down (bind c_80_16_1.down c_80_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_24_0 : PLift (cut 80 24 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_24_1 : PLift (cut 80 24 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_24_2 : PLift (cut 80 24 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_24_3 : PLift (rest 80 24 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_24 : Rows 80 24 25 := single (bind c_80_24_0.down (bind c_80_24_1.down (bind c_80_24_2.down c_80_24_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_25_0 : PLift (cut 80 25 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_25_1 : PLift (cut 80 25 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_25_2 : PLift (cut 80 25 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_25_3 : PLift (rest 80 25 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_25 : Rows 80 25 26 := single (bind c_80_25_0.down (bind c_80_25_1.down (bind c_80_25_2.down c_80_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_45 : PLift (many 80 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_80_45 : Rows 80 45 46 := block c_80_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_8_0 : PLift (cut 81 8 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_8_1 : PLift (rest 81 8 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_8 : Rows 81 8 9 := single (bind c_81_8_0.down c_81_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_25_0 : PLift (cut 81 25 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_25_1 : PLift (cut 81 25 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_25_2 : PLift (rest 81 25 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_25 : Rows 81 25 26 := single (bind c_81_25_0.down (bind c_81_25_1.down c_81_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_29_0 : PLift (cut 81 29 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_29_1 : PLift (cut 81 29 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_29_2 : PLift (cut 81 29 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_29_3 : PLift (cut 81 29 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_29_4 : PLift (rest 81 29 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_29 : Rows 81 29 30 := single (bind c_81_29_0.down (bind c_81_29_1.down (bind c_81_29_2.down (bind c_81_29_3.down c_81_29_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_42_0 : PLift (cut 81 42 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_42_1 : PLift (rest 81 42 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_42 : Rows 81 42 43 := single (bind c_81_42_0.down c_81_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_46_0 : PLift (cut 81 46 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_46_1 : PLift (cut 81 46 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_46_2 : PLift (cut 81 46 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_46_3 : PLift (rest 81 46 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_46 : Rows 81 46 47 := single (bind c_81_46_0.down (bind c_81_46_1.down (bind c_81_46_2.down c_81_46_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_51_0 : PLift (cut 81 51 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_51_1 : PLift (cut 81 51 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_51_2 : PLift (rest 81 51 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_51 : Rows 81 51 52 := single (bind c_81_51_0.down (bind c_81_51_1.down c_81_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_58 : PLift (many 81 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_81_58 : Rows 81 58 59 := block c_81_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_0 : PLift (many 82 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_0 : Rows 82 0 1 := block c_82_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_9_0 : PLift (cut 82 9 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_9_1 : PLift (rest 82 9 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_9 : Rows 82 9 10 := single (bind c_82_9_0.down c_82_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_22_0 : PLift (cut 82 22 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_22_1 : PLift (cut 82 22 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_22_2 : PLift (rest 82 22 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_22 : Rows 82 22 23 := single (bind c_82_22_0.down (bind c_82_22_1.down c_82_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_30 : PLift (many 82 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_30 : Rows 82 30 31 := block c_82_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_41_0 : PLift (cut 82 41 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_41_1 : PLift (rest 82 41 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_41 : Rows 82 41 42 := single (bind c_82_41_0.down c_82_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_44_0 : PLift (cut 82 44 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_44_1 : PLift (rest 82 44 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_44 : Rows 82 44 45 := single (bind c_82_44_0.down c_82_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_46 : PLift (many 82 46 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_46 : Rows 82 46 49 := block c_82_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_54_0 : PLift (cut 82 54 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_54_1 : PLift (rest 82 54 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_54 : Rows 82 54 55 := single (bind c_82_54_0.down c_82_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_15_0 : PLift (cut 83 15 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_15_1 : PLift (cut 83 15 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_15_2 : PLift (cut 83 15 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_15_3 : PLift (cut 83 15 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_15_4 : PLift (rest 83 15 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_15 : Rows 83 15 16 := single (bind c_83_15_0.down (bind c_83_15_1.down (bind c_83_15_2.down (bind c_83_15_3.down c_83_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_18_0 : PLift (cut 83 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_18_1 : PLift (cut 83 18 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_18_2 : PLift (cut 83 18 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_18_3 : PLift (cut 83 18 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_18_4 : PLift (rest 83 18 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_18 : Rows 83 18 19 := single (bind c_83_18_0.down (bind c_83_18_1.down (bind c_83_18_2.down (bind c_83_18_3.down c_83_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_22_0 : PLift (cut 83 22 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_22_1 : PLift (cut 83 22 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_22_2 : PLift (cut 83 22 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_22_3 : PLift (cut 83 22 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_22_4 : PLift (cut 83 22 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_22_5 : PLift (rest 83 22 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_22 : Rows 83 22 23 := single (bind c_83_22_0.down (bind c_83_22_1.down (bind c_83_22_2.down (bind c_83_22_3.down (bind c_83_22_4.down c_83_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_35_0 : PLift (cut 83 35 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_35_1 : PLift (rest 83 35 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_35 : Rows 83 35 36 := single (bind c_83_35_0.down c_83_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_43 : PLift (many 83 43 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_83_43 : Rows 83 43 45 := block c_83_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_20_0 : PLift (cut 84 20 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_20_1 : PLift (cut 84 20 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_20_2 : PLift (rest 84 20 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_20 : Rows 84 20 21 := single (bind c_84_20_0.down (bind c_84_20_1.down c_84_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_45_0 : PLift (cut 85 45 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_45_1 : PLift (cut 85 45 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_45_2 : PLift (cut 85 45 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_45_3 : PLift (rest 85 45 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_45 : Rows 85 45 46 := single (bind c_85_45_0.down (bind c_85_45_1.down (bind c_85_45_2.down c_85_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_51_0 : PLift (cut 85 51 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_51_1 : PLift (cut 85 51 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_51_2 : PLift (rest 85 51 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_51 : Rows 85 51 52 := single (bind c_85_51_0.down (bind c_85_51_1.down c_85_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_53_0 : PLift (cut 85 53 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_53_1 : PLift (rest 85 53 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_53 : Rows 85 53 54 := single (bind c_85_53_0.down c_85_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_56_0 : PLift (cut 85 56 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_56_1 : PLift (rest 85 56 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_56 : Rows 85 56 57 := single (bind c_85_56_0.down c_85_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_60 : PLift (many 85 60 30 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_60 : Rows 85 60 90 := block c_85_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_3_0 : PLift (cut 86 3 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_3_1 : PLift (cut 86 3 1 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_3_2 : PLift (cut 86 3 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_3_3 : PLift (rest 86 3 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_3 : Rows 86 3 4 := single (bind c_86_3_0.down (bind c_86_3_1.down (bind c_86_3_2.down c_86_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_26_0 : PLift (cut 86 26 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_26_1 : PLift (cut 86 26 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_26_2 : PLift (cut 86 26 5 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_26_3 : PLift (rest 86 26 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_26 : Rows 86 26 27 := single (bind c_86_26_0.down (bind c_86_26_1.down (bind c_86_26_2.down c_86_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_34 : PLift (many 86 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_34 : Rows 86 34 35 := block c_86_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_18_0 : PLift (cut 87 18 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_18_1 : PLift (rest 87 18 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_18 : Rows 87 18 19 := single (bind c_87_18_0.down c_87_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_27_0 : PLift (cut 87 27 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_27_1 : PLift (cut 87 27 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_27_2 : PLift (cut 87 27 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_27_3 : PLift (cut 87 27 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_27_4 : PLift (cut 87 27 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_27_5 : PLift (rest 87 27 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_27 : Rows 87 27 28 := single (bind c_87_27_0.down (bind c_87_27_1.down (bind c_87_27_2.down (bind c_87_27_3.down (bind c_87_27_4.down c_87_27_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_29_0 : PLift (cut 87 29 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_29_1 : PLift (cut 87 29 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_29_2 : PLift (rest 87 29 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_29 : Rows 87 29 30 := single (bind c_87_29_0.down (bind c_87_29_1.down c_87_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_0_0 : PLift (cut 88 0 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_0_1 : PLift (cut 88 0 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_0_2 : PLift (rest 88 0 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_0 : Rows 88 0 1 := single (bind c_88_0_0.down (bind c_88_0_1.down c_88_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_1_0 : PLift (cut 88 1 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_1_1 : PLift (cut 88 1 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_1_2 : PLift (cut 88 1 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_1_3 : PLift (cut 88 1 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_1_4 : PLift (cut 88 1 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_1_5 : PLift (rest 88 1 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_1 : Rows 88 1 2 := single (bind c_88_1_0.down (bind c_88_1_1.down (bind c_88_1_2.down (bind c_88_1_3.down (bind c_88_1_4.down c_88_1_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_25_0 : PLift (cut 88 25 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_25_1 : PLift (cut 88 25 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_25_2 : PLift (cut 88 25 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_25_3 : PLift (rest 88 25 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_25 : Rows 88 25 26 := single (bind c_88_25_0.down (bind c_88_25_1.down (bind c_88_25_2.down c_88_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_30_0 : PLift (cut 88 30 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_30_1 : PLift (cut 88 30 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_30_2 : PLift (rest 88 30 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_30 : Rows 88 30 31 := single (bind c_88_30_0.down (bind c_88_30_1.down c_88_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_34 : PLift (many 88 34 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_88_34 : Rows 88 34 35 := block c_88_34.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_35_0 : PLift (cut 88 35 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_35_1 : PLift (rest 88 35 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_35 : Rows 88 35 36 := single (bind c_88_35_0.down c_88_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_40 : PLift (many 88 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_88_40 : Rows 88 40 41 := block c_88_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_60_0 : PLift (cut 88 60 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_60_1 : PLift (rest 88 60 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_60 : Rows 88 60 61 := single (bind c_88_60_0.down c_88_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_10_0 : PLift (cut 89 10 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_10_1 : PLift (cut 89 10 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_10_2 : PLift (cut 89 10 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_10_3 : PLift (rest 89 10 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_10 : Rows 89 10 11 := single (bind c_89_10_0.down (bind c_89_10_1.down (bind c_89_10_2.down c_89_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_29_0 : PLift (cut 89 29 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_29_1 : PLift (cut 89 29 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_29_2 : PLift (cut 89 29 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_29_3 : PLift (cut 89 29 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_29_4 : PLift (cut 89 29 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_29_5 : PLift (cut 89 29 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_29_6 : PLift (rest 89 29 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_29 : Rows 89 29 30 := single (bind c_89_29_0.down (bind c_89_29_1.down (bind c_89_29_2.down (bind c_89_29_3.down (bind c_89_29_4.down (bind c_89_29_5.down c_89_29_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_2_0 : PLift (cut 90 2 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_2_1 : PLift (rest 90 2 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_2 : Rows 90 2 3 := single (bind c_90_2_0.down c_90_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_6_0 : PLift (cut 90 6 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_6_1 : PLift (cut 90 6 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_6_2 : PLift (rest 90 6 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_6 : Rows 90 6 7 := single (bind c_90_6_0.down (bind c_90_6_1.down c_90_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_45 : PLift (many 90 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_90_45 : Rows 90 45 47 := block c_90_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_0 : PLift (cut 91 0 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_1 : PLift (cut 91 0 1 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_2 : PLift (cut 91 0 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_3 : PLift (cut 91 0 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_4 : PLift (cut 91 0 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_5 : PLift (cut 91 0 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_6 : PLift (cut 91 0 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_0_7 : PLift (rest 91 0 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_0 : Rows 91 0 1 := single (bind c_91_0_0.down (bind c_91_0_1.down (bind c_91_0_2.down (bind c_91_0_3.down (bind c_91_0_4.down (bind c_91_0_5.down (bind c_91_0_6.down c_91_0_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_7_0 : PLift (cut 91 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_7_1 : PLift (cut 91 7 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_7_2 : PLift (cut 91 7 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_7_3 : PLift (cut 91 7 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_7_4 : PLift (rest 91 7 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_7 : Rows 91 7 8 := single (bind c_91_7_0.down (bind c_91_7_1.down (bind c_91_7_2.down (bind c_91_7_3.down c_91_7_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_17_0 : PLift (cut 91 17 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_17_1 : PLift (cut 91 17 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_17_2 : PLift (cut 91 17 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_17_3 : PLift (rest 91 17 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_17 : Rows 91 17 18 := single (bind c_91_17_0.down (bind c_91_17_1.down (bind c_91_17_2.down c_91_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_18_0 : PLift (cut 91 18 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_18_1 : PLift (cut 91 18 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_18_2 : PLift (cut 91 18 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_18_3 : PLift (rest 91 18 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_18 : Rows 91 18 19 := single (bind c_91_18_0.down (bind c_91_18_1.down (bind c_91_18_2.down c_91_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_23_0 : PLift (cut 91 23 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_23_1 : PLift (cut 91 23 6 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_23_2 : PLift (rest 91 23 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_23 : Rows 91 23 24 := single (bind c_91_23_0.down (bind c_91_23_1.down c_91_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_45_0 : PLift (cut 91 45 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_45_1 : PLift (cut 91 45 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_45_2 : PLift (cut 91 45 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_45_3 : PLift (rest 91 45 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_45 : Rows 91 45 46 := single (bind c_91_45_0.down (bind c_91_45_1.down (bind c_91_45_2.down c_91_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_51 : PLift (many 91 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_51 : Rows 91 51 52 := block c_91_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_54_0 : PLift (cut 91 54 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_54_1 : PLift (rest 91 54 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_54 : Rows 91 54 55 := single (bind c_91_54_0.down c_91_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_10 : PLift (many 92 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_92_10 : Rows 92 10 11 := block c_92_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_19_0 : PLift (cut 92 19 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_19_1 : PLift (cut 92 19 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_19_2 : PLift (rest 92 19 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_19 : Rows 92 19 20 := single (bind c_92_19_0.down (bind c_92_19_1.down c_92_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_40 : PLift (many 92 40 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_92_40 : Rows 92 40 42 := block c_92_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_48 : PLift (many 92 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_92_48 : Rows 92 48 49 := block c_92_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_51_0 : PLift (cut 92 51 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_51_1 : PLift (cut 92 51 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_51_2 : PLift (rest 92 51 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_51 : Rows 92 51 52 := single (bind c_92_51_0.down (bind c_92_51_1.down c_92_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_2_0 : PLift (cut 93 2 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_2_1 : PLift (rest 93 2 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_2 : Rows 93 2 3 := single (bind c_93_2_0.down c_93_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_0 : PLift (cut 93 12 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_1 : PLift (cut 93 12 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_2 : PLift (cut 93 12 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_3 : PLift (cut 93 12 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_4 : PLift (cut 93 12 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_5 : PLift (cut 93 12 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_6 : PLift (cut 93 12 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_7 : PLift (cut 93 12 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_8 : PLift (cut 93 12 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_9 : PLift (cut 93 12 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_10 : PLift (cut 93 12 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_11 : PLift (cut 93 12 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_12_12 : PLift (rest 93 12 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_12 : Rows 93 12 13 := single (bind c_93_12_0.down (bind c_93_12_1.down (bind c_93_12_2.down (bind c_93_12_3.down (bind c_93_12_4.down (bind c_93_12_5.down (bind c_93_12_6.down (bind c_93_12_7.down (bind c_93_12_8.down (bind c_93_12_9.down (bind c_93_12_10.down (bind c_93_12_11.down c_93_12_12.down))))))))))))

end KThree.SupportBatch3
