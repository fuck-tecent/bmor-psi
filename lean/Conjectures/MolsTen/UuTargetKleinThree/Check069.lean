import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_0_0 : PLift (cut 69 0 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_0_1 : PLift (rest 69 0 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_0 : Rows 69 0 1 := single (bind c_69_0_0.down c_69_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_3_0 : PLift (cut 69 3 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_3_1 : PLift (cut 69 3 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_3_2 : PLift (rest 69 3 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_3 : Rows 69 3 4 := single (bind c_69_3_0.down (bind c_69_3_1.down c_69_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_4_0 : PLift (cut 69 4 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_4_1 : PLift (cut 69 4 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_4_2 : PLift (cut 69 4 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_4_3 : PLift (rest 69 4 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_4 : Rows 69 4 5 := single (bind c_69_4_0.down (bind c_69_4_1.down (bind c_69_4_2.down c_69_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_15_0 : PLift (cut 69 15 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_15_1 : PLift (cut 69 15 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_15_2 : PLift (cut 69 15 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_15_3 : PLift (rest 69 15 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_15 : Rows 69 15 16 := single (bind c_69_15_0.down (bind c_69_15_1.down (bind c_69_15_2.down c_69_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_22 : PLift (many 69 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_69_22 : Rows 69 22 23 := block c_69_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_56 : PLift (many 69 56 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_69_56 : Rows 69 56 59 := block c_69_56.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_0_0 : PLift (cut 70 0 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_0_1 : PLift (cut 70 0 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_0_2 : PLift (cut 70 0 34 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_0_3 : PLift (rest 70 0 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_0 : Rows 70 0 1 := single (bind c_70_0_0.down (bind c_70_0_1.down (bind c_70_0_2.down c_70_0_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_26_0 : PLift (cut 70 26 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_26_1 : PLift (cut 70 26 25 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_26_2 : PLift (rest 70 26 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_26 : Rows 70 26 27 := single (bind c_70_26_0.down (bind c_70_26_1.down c_70_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_55_0 : PLift (cut 70 55 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_55_1 : PLift (cut 70 55 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_55_2 : PLift (cut 70 55 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_55_3 : PLift (rest 70 55 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_55 : Rows 70 55 56 := single (bind c_70_55_0.down (bind c_70_55_1.down (bind c_70_55_2.down c_70_55_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_86_0 : PLift (cut 70 86 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_86_1 : PLift (cut 70 86 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_86_2 : PLift (rest 70 86 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_86 : Rows 70 86 87 := single (bind c_70_86_0.down (bind c_70_86_1.down c_70_86_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_102 : PLift (many 70 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_70_102 : Rows 70 102 103 := block c_70_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_16_0 : PLift (cut 71 16 0 45 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_16_1 : PLift (rest 71 16 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_16 : Rows 71 16 17 := single (bind c_71_16_0.down c_71_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_28_0 : PLift (cut 71 28 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_28_1 : PLift (cut 71 28 15 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_28_2 : PLift (cut 71 28 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_28_3 : PLift (rest 71 28 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_28 : Rows 71 28 29 := single (bind c_71_28_0.down (bind c_71_28_1.down (bind c_71_28_2.down c_71_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_29_0 : PLift (cut 71 29 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_29_1 : PLift (cut 71 29 24 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_29_2 : PLift (cut 71 29 37 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_29_3 : PLift (rest 71 29 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_29 : Rows 71 29 30 := single (bind c_71_29_0.down (bind c_71_29_1.down (bind c_71_29_2.down c_71_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_44_0 : PLift (cut 71 44 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_44_1 : PLift (cut 71 44 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_44_2 : PLift (cut 71 44 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_44_3 : PLift (cut 71 44 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_44_4 : PLift (cut 71 44 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_44_5 : PLift (rest 71 44 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_44 : Rows 71 44 45 := single (bind c_71_44_0.down (bind c_71_44_1.down (bind c_71_44_2.down (bind c_71_44_3.down (bind c_71_44_4.down c_71_44_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_47 : PLift (many 71 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_47 : Rows 71 47 48 := block c_71_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_51_0 : PLift (cut 71 51 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_51_1 : PLift (rest 71 51 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_51 : Rows 71 51 52 := single (bind c_71_51_0.down c_71_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_61_0 : PLift (cut 71 61 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_61_1 : PLift (rest 71 61 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_61 : Rows 71 61 62 := single (bind c_71_61_0.down c_71_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_77 : PLift (many 71 77 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_77 : Rows 71 77 80 := block c_71_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_94 : PLift (many 71 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_94 : Rows 71 94 95 := block c_71_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_103_0 : PLift (cut 71 103 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_103_1 : PLift (rest 71 103 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_103 : Rows 71 103 104 := single (bind c_71_103_0.down c_71_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_4_0 : PLift (cut 72 4 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_4_1 : PLift (rest 72 4 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_4 : Rows 72 4 5 := single (bind c_72_4_0.down c_72_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_5_0 : PLift (cut 72 5 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_5_1 : PLift (cut 72 5 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_5_2 : PLift (rest 72 5 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_5 : Rows 72 5 6 := single (bind c_72_5_0.down (bind c_72_5_1.down c_72_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_19 : PLift (many 72 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_72_19 : Rows 72 19 20 := block c_72_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_14_0 : PLift (cut 73 14 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_14_1 : PLift (cut 73 14 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_14_2 : PLift (rest 73 14 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_73_14 : Rows 73 14 15 := single (bind c_73_14_0.down (bind c_73_14_1.down c_73_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_18_0 : PLift (cut 73 18 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_18_1 : PLift (rest 73 18 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_73_18 : Rows 73 18 19 := single (bind c_73_18_0.down c_73_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_14_0 : PLift (cut 74 14 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_14_1 : PLift (rest 74 14 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_14 : Rows 74 14 15 := single (bind c_74_14_0.down c_74_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_3_0 : PLift (cut 75 3 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_3_1 : PLift (rest 75 3 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_3 : Rows 75 3 4 := single (bind c_75_3_0.down c_75_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_16 : PLift (many 75 16 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_16 : Rows 75 16 19 := block c_75_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_21 : PLift (many 75 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_21 : Rows 75 21 22 := block c_75_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_25_0 : PLift (cut 75 25 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_25_1 : PLift (cut 75 25 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_25_2 : PLift (rest 75 25 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_25 : Rows 75 25 26 := single (bind c_75_25_0.down (bind c_75_25_1.down c_75_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_55 : PLift (many 75 55 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_55 : Rows 75 55 58 := block c_75_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_1_0 : PLift (cut 76 1 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_1_1 : PLift (rest 76 1 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_1 : Rows 76 1 2 := single (bind c_76_1_0.down c_76_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_20_0 : PLift (cut 76 20 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_20_1 : PLift (cut 76 20 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_20_2 : PLift (cut 76 20 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_20_3 : PLift (cut 76 20 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_20_4 : PLift (cut 76 20 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_20_5 : PLift (cut 76 20 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_20_6 : PLift (rest 76 20 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_20 : Rows 76 20 21 := single (bind c_76_20_0.down (bind c_76_20_1.down (bind c_76_20_2.down (bind c_76_20_3.down (bind c_76_20_4.down (bind c_76_20_5.down c_76_20_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_50 : PLift (many 76 50 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_76_50 : Rows 76 50 53 := block c_76_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_4 : PLift (many 77 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_4 : Rows 77 4 5 := block c_77_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_20 : PLift (many 77 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_20 : Rows 77 20 21 := block c_77_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_23 : PLift (many 77 23 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_23 : Rows 77 23 26 := block c_77_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_49 : PLift (many 77 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_49 : Rows 77 49 50 := block c_77_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_5 : PLift (many 78 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_78_5 : Rows 78 5 6 := block c_78_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_11_0 : PLift (cut 78 11 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_11_1 : PLift (cut 78 11 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_11_2 : PLift (rest 78 11 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_11 : Rows 78 11 12 := single (bind c_78_11_0.down (bind c_78_11_1.down c_78_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_12 : PLift (many 78 12 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_78_12 : Rows 78 12 14 := block c_78_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_11_0 : PLift (cut 79 11 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_11_1 : PLift (cut 79 11 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_11_2 : PLift (cut 79 11 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_11_3 : PLift (cut 79 11 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_11_4 : PLift (cut 79 11 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_11_5 : PLift (rest 79 11 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_11 : Rows 79 11 12 := single (bind c_79_11_0.down (bind c_79_11_1.down (bind c_79_11_2.down (bind c_79_11_3.down (bind c_79_11_4.down c_79_11_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_16_0 : PLift (cut 79 16 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_16_1 : PLift (rest 79 16 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_16 : Rows 79 16 17 := single (bind c_79_16_0.down c_79_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_22_0 : PLift (cut 79 22 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_22_1 : PLift (cut 79 22 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_22_2 : PLift (cut 79 22 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_22_3 : PLift (cut 79 22 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_22_4 : PLift (cut 79 22 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_22_5 : PLift (rest 79 22 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_22 : Rows 79 22 23 := single (bind c_79_22_0.down (bind c_79_22_1.down (bind c_79_22_2.down (bind c_79_22_3.down (bind c_79_22_4.down c_79_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_36 : PLift (many 79 36 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_79_36 : Rows 79 36 38 := block c_79_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_3 : PLift (many 80 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_80_3 : Rows 80 3 4 := block c_80_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_28_0 : PLift (cut 80 28 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_28_1 : PLift (cut 80 28 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_28_2 : PLift (rest 80 28 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_28 : Rows 80 28 29 := single (bind c_80_28_0.down (bind c_80_28_1.down c_80_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_38_0 : PLift (cut 80 38 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_38_1 : PLift (rest 80 38 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_38 : Rows 80 38 39 := single (bind c_80_38_0.down c_80_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_43 : PLift (many 80 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_80_43 : Rows 80 43 44 := block c_80_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_47_0 : PLift (cut 80 47 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_47_1 : PLift (cut 80 47 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_47_2 : PLift (cut 80 47 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_47_3 : PLift (rest 80 47 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_47 : Rows 80 47 48 := single (bind c_80_47_0.down (bind c_80_47_1.down (bind c_80_47_2.down c_80_47_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_0_0 : PLift (cut 81 0 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_0_1 : PLift (cut 81 0 2 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_0_2 : PLift (cut 81 0 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_0_3 : PLift (rest 81 0 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_0 : Rows 81 0 1 := single (bind c_81_0_0.down (bind c_81_0_1.down (bind c_81_0_2.down c_81_0_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_13_0 : PLift (cut 81 13 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_13_1 : PLift (cut 81 13 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_13_2 : PLift (cut 81 13 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_13_3 : PLift (rest 81 13 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_13 : Rows 81 13 14 := single (bind c_81_13_0.down (bind c_81_13_1.down (bind c_81_13_2.down c_81_13_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_24_0 : PLift (cut 81 24 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_24_1 : PLift (cut 81 24 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_24_2 : PLift (rest 81 24 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_24 : Rows 81 24 25 := single (bind c_81_24_0.down (bind c_81_24_1.down c_81_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_52_0 : PLift (cut 81 52 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_52_1 : PLift (rest 81 52 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_52 : Rows 81 52 53 := single (bind c_81_52_0.down c_81_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_10_0 : PLift (cut 82 10 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_10_1 : PLift (cut 82 10 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_10_2 : PLift (rest 82 10 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_10 : Rows 82 10 11 := single (bind c_82_10_0.down (bind c_82_10_1.down c_82_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_24_0 : PLift (cut 82 24 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_24_1 : PLift (rest 82 24 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_24 : Rows 82 24 25 := single (bind c_82_24_0.down c_82_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_26_0 : PLift (cut 82 26 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_26_1 : PLift (rest 82 26 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_26 : Rows 82 26 27 := single (bind c_82_26_0.down c_82_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_42_0 : PLift (cut 82 42 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_42_1 : PLift (rest 82 42 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_42 : Rows 82 42 43 := single (bind c_82_42_0.down c_82_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_43 : PLift (many 82 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_43 : Rows 82 43 44 := block c_82_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_45 : PLift (many 82 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_45 : Rows 82 45 46 := block c_82_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_56_0 : PLift (cut 82 56 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_56_1 : PLift (rest 82 56 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_82_56 : Rows 82 56 57 := single (bind c_82_56_0.down c_82_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_27_0 : PLift (cut 83 27 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_27_1 : PLift (cut 83 27 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_27_2 : PLift (cut 83 27 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_27_3 : PLift (cut 83 27 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_27_4 : PLift (rest 83 27 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_27 : Rows 83 27 28 := single (bind c_83_27_0.down (bind c_83_27_1.down (bind c_83_27_2.down (bind c_83_27_3.down c_83_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_40_0 : PLift (cut 83 40 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_40_1 : PLift (rest 83 40 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_40 : Rows 83 40 41 := single (bind c_83_40_0.down c_83_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_47_0 : PLift (cut 83 47 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_47_1 : PLift (cut 83 47 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_47_2 : PLift (rest 83 47 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_47 : Rows 83 47 48 := single (bind c_83_47_0.down (bind c_83_47_1.down c_83_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_50_0 : PLift (cut 83 50 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_50_1 : PLift (rest 83 50 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_50 : Rows 83 50 51 := single (bind c_83_50_0.down c_83_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_51 : PLift (many 83 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_83_51 : Rows 83 51 52 := block c_83_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_54_0 : PLift (cut 83 54 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_54_1 : PLift (cut 83 54 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_54_2 : PLift (cut 83 54 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_54_3 : PLift (rest 83 54 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_54 : Rows 83 54 55 := single (bind c_83_54_0.down (bind c_83_54_1.down (bind c_83_54_2.down c_83_54_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_11_0 : PLift (cut 84 11 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_11_1 : PLift (cut 84 11 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_11_2 : PLift (cut 84 11 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_11_3 : PLift (cut 84 11 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_11_4 : PLift (rest 84 11 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_11 : Rows 84 11 12 := single (bind c_84_11_0.down (bind c_84_11_1.down (bind c_84_11_2.down (bind c_84_11_3.down c_84_11_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_29_0 : PLift (cut 84 29 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_29_1 : PLift (cut 84 29 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_29_2 : PLift (cut 84 29 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_29_3 : PLift (rest 84 29 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_29 : Rows 84 29 30 := single (bind c_84_29_0.down (bind c_84_29_1.down (bind c_84_29_2.down c_84_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_38 : PLift (many 84 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_84_38 : Rows 84 38 39 := block c_84_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_39 : PLift (many 84 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_84_39 : Rows 84 39 40 := block c_84_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_43_0 : PLift (cut 84 43 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_43_1 : PLift (rest 84 43 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_43 : Rows 84 43 44 := single (bind c_84_43_0.down c_84_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_55_0 : PLift (cut 84 55 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_55_1 : PLift (rest 84 55 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_55 : Rows 84 55 56 := single (bind c_84_55_0.down c_84_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_12 : PLift (many 85 12 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_12 : Rows 85 12 14 := block c_85_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_18 : PLift (many 85 18 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_18 : Rows 85 18 20 := block c_85_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_22_0 : PLift (cut 85 22 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_22_1 : PLift (cut 85 22 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_22_2 : PLift (cut 85 22 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_22_3 : PLift (cut 85 22 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_22_4 : PLift (cut 85 22 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_22_5 : PLift (cut 85 22 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_22_6 : PLift (rest 85 22 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_22 : Rows 85 22 23 := single (bind c_85_22_0.down (bind c_85_22_1.down (bind c_85_22_2.down (bind c_85_22_3.down (bind c_85_22_4.down (bind c_85_22_5.down c_85_22_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_55_0 : PLift (cut 85 55 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_55_1 : PLift (rest 85 55 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_55 : Rows 85 55 56 := single (bind c_85_55_0.down c_85_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_11_0 : PLift (cut 86 11 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_11_1 : PLift (cut 86 11 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_11_2 : PLift (cut 86 11 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_11_3 : PLift (cut 86 11 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_11_4 : PLift (rest 86 11 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_11 : Rows 86 11 12 := single (bind c_86_11_0.down (bind c_86_11_1.down (bind c_86_11_2.down (bind c_86_11_3.down c_86_11_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_16_0 : PLift (cut 86 16 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_16_1 : PLift (cut 86 16 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_16_2 : PLift (cut 86 16 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_16_3 : PLift (cut 86 16 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_16_4 : PLift (cut 86 16 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_16_5 : PLift (cut 86 16 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_16_6 : PLift (rest 86 16 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_16 : Rows 86 16 17 := single (bind c_86_16_0.down (bind c_86_16_1.down (bind c_86_16_2.down (bind c_86_16_3.down (bind c_86_16_4.down (bind c_86_16_5.down c_86_16_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_37 : PLift (many 86 37 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_86_37 : Rows 86 37 39 := block c_86_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_57_0 : PLift (cut 86 57 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_57_1 : PLift (rest 86 57 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_57 : Rows 86 57 58 := single (bind c_86_57_0.down c_86_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_11_0 : PLift (cut 87 11 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_11_1 : PLift (cut 87 11 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_11_2 : PLift (rest 87 11 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_11 : Rows 87 11 12 := single (bind c_87_11_0.down (bind c_87_11_1.down c_87_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_30_0 : PLift (cut 87 30 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_30_1 : PLift (cut 87 30 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_30_2 : PLift (rest 87 30 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_30 : Rows 87 30 31 := single (bind c_87_30_0.down (bind c_87_30_1.down c_87_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_31 : PLift (many 87 31 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_31 : Rows 87 31 32 := block c_87_31.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_36_0 : PLift (cut 88 36 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_36_1 : PLift (rest 88 36 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_36 : Rows 88 36 37 := single (bind c_88_36_0.down c_88_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_46_0 : PLift (cut 88 46 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_46_1 : PLift (rest 88 46 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_46 : Rows 88 46 47 := single (bind c_88_46_0.down c_88_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_20_0 : PLift (cut 89 20 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_20_1 : PLift (cut 89 20 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_20_2 : PLift (cut 89 20 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_20_3 : PLift (cut 89 20 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_20_4 : PLift (rest 89 20 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_20 : Rows 89 20 21 := single (bind c_89_20_0.down (bind c_89_20_1.down (bind c_89_20_2.down (bind c_89_20_3.down c_89_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_39_0 : PLift (cut 89 39 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_39_1 : PLift (cut 89 39 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_39_2 : PLift (rest 89 39 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_39 : Rows 89 39 40 := single (bind c_89_39_0.down (bind c_89_39_1.down c_89_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_53 : PLift (many 89 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_89_53 : Rows 89 53 54 := block c_89_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_8_0 : PLift (cut 90 8 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_8_1 : PLift (cut 90 8 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_8_2 : PLift (rest 90 8 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_8 : Rows 90 8 9 := single (bind c_90_8_0.down (bind c_90_8_1.down c_90_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_9_0 : PLift (cut 90 9 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_9_1 : PLift (cut 90 9 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_9_2 : PLift (cut 90 9 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_9_3 : PLift (rest 90 9 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_9 : Rows 90 9 10 := single (bind c_90_9_0.down (bind c_90_9_1.down (bind c_90_9_2.down c_90_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_0 : PLift (cut 90 13 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_1 : PLift (cut 90 13 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_2 : PLift (cut 90 13 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_3 : PLift (cut 90 13 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_4 : PLift (cut 90 13 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_5 : PLift (cut 90 13 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_6 : PLift (cut 90 13 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_7 : PLift (cut 90 13 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_8 : PLift (cut 90 13 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_13_9 : PLift (rest 90 13 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_13 : Rows 90 13 14 := single (bind c_90_13_0.down (bind c_90_13_1.down (bind c_90_13_2.down (bind c_90_13_3.down (bind c_90_13_4.down (bind c_90_13_5.down (bind c_90_13_6.down (bind c_90_13_7.down (bind c_90_13_8.down c_90_13_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_14 : PLift (many 90 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_90_14 : Rows 90 14 15 := block c_90_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_20_0 : PLift (cut 90 20 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_20_1 : PLift (cut 90 20 9 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_20_2 : PLift (rest 90 20 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_20 : Rows 90 20 21 := single (bind c_90_20_0.down (bind c_90_20_1.down c_90_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_55_0 : PLift (cut 90 55 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_55_1 : PLift (cut 90 55 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_55_2 : PLift (rest 90 55 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_55 : Rows 90 55 56 := single (bind c_90_55_0.down (bind c_90_55_1.down c_90_55_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_2_0 : PLift (cut 91 2 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_2_1 : PLift (cut 91 2 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_2_2 : PLift (cut 91 2 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_2_3 : PLift (cut 91 2 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_2_4 : PLift (cut 91 2 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_2_5 : PLift (rest 91 2 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_2 : Rows 91 2 3 := single (bind c_91_2_0.down (bind c_91_2_1.down (bind c_91_2_2.down (bind c_91_2_3.down (bind c_91_2_4.down c_91_2_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_4_0 : PLift (cut 91 4 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_4_1 : PLift (cut 91 4 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_4_2 : PLift (rest 91 4 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_4 : Rows 91 4 5 := single (bind c_91_4_0.down (bind c_91_4_1.down c_91_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_16_0 : PLift (cut 91 16 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_16_1 : PLift (cut 91 16 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_16_2 : PLift (cut 91 16 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_16_3 : PLift (rest 91 16 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_16 : Rows 91 16 17 := single (bind c_91_16_0.down (bind c_91_16_1.down (bind c_91_16_2.down c_91_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_30_0 : PLift (cut 91 30 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_30_1 : PLift (rest 91 30 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_30 : Rows 91 30 31 := single (bind c_91_30_0.down c_91_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_38 : PLift (many 91 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_38 : Rows 91 38 39 := block c_91_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_47_0 : PLift (cut 91 47 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_47_1 : PLift (rest 91 47 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_47 : Rows 91 47 48 := single (bind c_91_47_0.down c_91_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_52_0 : PLift (cut 91 52 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_52_1 : PLift (cut 91 52 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_52_2 : PLift (rest 91 52 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_52 : Rows 91 52 53 := single (bind c_91_52_0.down (bind c_91_52_1.down c_91_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_56_0 : PLift (cut 91 56 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_56_1 : PLift (rest 91 56 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_56 : Rows 91 56 57 := single (bind c_91_56_0.down c_91_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_7 : PLift (many 92 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_92_7 : Rows 92 7 8 := block c_92_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_26 : PLift (many 92 26 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_92_26 : Rows 92 26 27 := block c_92_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_52 : PLift (many 92 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_92_52 : Rows 92 52 53 := block c_92_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_54_0 : PLift (cut 92 54 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_54_1 : PLift (rest 92 54 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_54 : Rows 92 54 55 := single (bind c_92_54_0.down c_92_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_47 : PLift (many 93 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_47 : Rows 93 47 48 := block c_93_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_55_0 : PLift (cut 93 55 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_55_1 : PLift (rest 93 55 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_55 : Rows 93 55 56 := single (bind c_93_55_0.down c_93_55_1.down)

end KThree.SupportBatch3
