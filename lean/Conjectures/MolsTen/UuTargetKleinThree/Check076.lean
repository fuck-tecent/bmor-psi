import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_8_0 : PLift (cut 69 8 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_8_1 : PLift (cut 69 8 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_8_2 : PLift (rest 69 8 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_8 : Rows 69 8 9 := single (bind c_69_8_0.down (bind c_69_8_1.down c_69_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_9_0 : PLift (cut 69 9 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_9_1 : PLift (cut 69 9 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_9_2 : PLift (rest 69 9 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_9 : Rows 69 9 10 := single (bind c_69_9_0.down (bind c_69_9_1.down c_69_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_14_0 : PLift (cut 69 14 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_14_1 : PLift (cut 69 14 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_14_2 : PLift (rest 69 14 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_14 : Rows 69 14 15 := single (bind c_69_14_0.down (bind c_69_14_1.down c_69_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_16_0 : PLift (cut 69 16 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_16_1 : PLift (rest 69 16 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_16 : Rows 69 16 17 := single (bind c_69_16_0.down c_69_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_41_0 : PLift (cut 69 41 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_41_1 : PLift (cut 69 41 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_41_2 : PLift (rest 69 41 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_69_41 : Rows 69 41 42 := single (bind c_69_41_0.down (bind c_69_41_1.down c_69_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_69_64 : PLift (many 69 64 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_69_64 : Rows 69 64 65 := block c_69_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_45_0 : PLift (cut 70 45 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_45_1 : PLift (cut 70 45 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_45_2 : PLift (cut 70 45 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_45_3 : PLift (cut 70 45 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_45_4 : PLift (rest 70 45 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_45 : Rows 70 45 46 := single (bind c_70_45_0.down (bind c_70_45_1.down (bind c_70_45_2.down (bind c_70_45_3.down c_70_45_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_60_0 : PLift (cut 70 60 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_60_1 : PLift (cut 70 60 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_60_2 : PLift (rest 70 60 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_60 : Rows 70 60 61 := single (bind c_70_60_0.down (bind c_70_60_1.down c_70_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_67_0 : PLift (cut 70 67 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_67_1 : PLift (cut 70 67 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_67_2 : PLift (cut 70 67 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_67_3 : PLift (rest 70 67 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_67 : Rows 70 67 68 := single (bind c_70_67_0.down (bind c_70_67_1.down (bind c_70_67_2.down c_70_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_77_0 : PLift (cut 70 77 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_77_1 : PLift (rest 70 77 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_77 : Rows 70 77 78 := single (bind c_70_77_0.down c_70_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_92_0 : PLift (cut 70 92 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_92_1 : PLift (cut 70 92 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_92_2 : PLift (rest 70 92 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_92 : Rows 70 92 93 := single (bind c_70_92_0.down (bind c_70_92_1.down c_70_92_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_100 : PLift (many 70 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_70_100 : Rows 70 100 101 := block c_70_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_107_0 : PLift (cut 70 107 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_70_107_1 : PLift (rest 70 107 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_70_107 : Rows 70 107 108 := single (bind c_70_107_0.down c_70_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_1_0 : PLift (cut 71 1 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_1_1 : PLift (rest 71 1 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_1 : Rows 71 1 2 := single (bind c_71_1_0.down c_71_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_4_0 : PLift (cut 71 4 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_4_1 : PLift (cut 71 4 22 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_4_2 : PLift (rest 71 4 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_4 : Rows 71 4 5 := single (bind c_71_4_0.down (bind c_71_4_1.down c_71_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_0 : PLift (cut 71 33 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_1 : PLift (cut 71 33 16 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_2 : PLift (cut 71 33 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_3 : PLift (cut 71 33 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_4 : PLift (cut 71 33 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_5 : PLift (cut 71 33 31 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_6 : PLift (cut 71 33 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_7 : PLift (cut 71 33 44 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_33_8 : PLift (rest 71 33 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_33 : Rows 71 33 34 := single (bind c_71_33_0.down (bind c_71_33_1.down (bind c_71_33_2.down (bind c_71_33_3.down (bind c_71_33_4.down (bind c_71_33_5.down (bind c_71_33_6.down (bind c_71_33_7.down c_71_33_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_37_0 : PLift (cut 71 37 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_37_1 : PLift (rest 71 37 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_37 : Rows 71 37 38 := single (bind c_71_37_0.down c_71_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_43_0 : PLift (cut 71 43 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_43_1 : PLift (cut 71 43 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_43_2 : PLift (cut 71 43 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_43_3 : PLift (rest 71 43 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_43 : Rows 71 43 44 := single (bind c_71_43_0.down (bind c_71_43_1.down (bind c_71_43_2.down c_71_43_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_0 : PLift (cut 71 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_1 : PLift (cut 71 59 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_2 : PLift (cut 71 59 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_3 : PLift (cut 71 59 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_4 : PLift (cut 71 59 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_5 : PLift (cut 71 59 18 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_6 : PLift (cut 71 59 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_59_7 : PLift (rest 71 59 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_59 : Rows 71 59 60 := single (bind c_71_59_0.down (bind c_71_59_1.down (bind c_71_59_2.down (bind c_71_59_3.down (bind c_71_59_4.down (bind c_71_59_5.down (bind c_71_59_6.down c_71_59_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_67_0 : PLift (cut 71 67 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_67_1 : PLift (cut 71 67 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_67_2 : PLift (cut 71 67 16 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_67_3 : PLift (rest 71 67 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_67 : Rows 71 67 68 := single (bind c_71_67_0.down (bind c_71_67_1.down (bind c_71_67_2.down c_71_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_70_0 : PLift (cut 71 70 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_70_1 : PLift (cut 71 70 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_70_2 : PLift (cut 71 70 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_70_3 : PLift (rest 71 70 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_71_70 : Rows 71 70 71 := single (bind c_71_70_0.down (bind c_71_70_1.down (bind c_71_70_2.down c_71_70_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_82 : PLift (many 71 82 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_82 : Rows 71 82 86 := block c_71_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_71_90 : PLift (many 71 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_71_90 : Rows 71 90 91 := block c_71_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_22_0 : PLift (cut 72 22 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_72_22_1 : PLift (rest 72 22 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_72_22 : Rows 72 22 23 := single (bind c_72_22_0.down c_72_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_73_46 : PLift (many 73 46 11 = true) := ⟨batched (by decide +kernel)⟩
theorem r_73_46 : Rows 73 46 57 := block c_73_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_19 : PLift (many 74 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_74_19 : Rows 74 19 20 := block c_74_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_20_0 : PLift (cut 74 20 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_20_1 : PLift (cut 74 20 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_20_2 : PLift (cut 74 20 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_20_3 : PLift (cut 74 20 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_20_4 : PLift (cut 74 20 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_74_20_5 : PLift (rest 74 20 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_74_20 : Rows 74 20 21 := single (bind c_74_20_0.down (bind c_74_20_1.down (bind c_74_20_2.down (bind c_74_20_3.down (bind c_74_20_4.down c_74_20_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_1_0 : PLift (cut 75 1 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_1_1 : PLift (rest 75 1 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_75_1 : Rows 75 1 2 := single (bind c_75_1_0.down c_75_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_45 : PLift (many 75 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_45 : Rows 75 45 47 := block c_75_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_75_58 : PLift (many 75 58 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_75_58 : Rows 75 58 93 := block c_75_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_9_0 : PLift (cut 76 9 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_76_9_1 : PLift (rest 76 9 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_76_9 : Rows 76 9 10 := single (bind c_76_9_0.down c_76_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_0 : PLift (many 77 0 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_0 : Rows 77 0 2 := block c_77_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_7 : PLift (many 77 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_7 : Rows 77 7 8 := block c_77_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_77_39 : PLift (many 77 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_77_39 : Rows 77 39 40 := block c_77_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_9_0 : PLift (cut 78 9 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_9_1 : PLift (cut 78 9 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_9_2 : PLift (cut 78 9 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_9_3 : PLift (rest 78 9 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_9 : Rows 78 9 10 := single (bind c_78_9_0.down (bind c_78_9_1.down (bind c_78_9_2.down c_78_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_45 : PLift (many 78 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_78_45 : Rows 78 45 46 := block c_78_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_58_0 : PLift (cut 78 58 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_58_1 : PLift (cut 78 58 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_78_58_2 : PLift (rest 78 58 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_78_58 : Rows 78 58 59 := single (bind c_78_58_0.down (bind c_78_58_1.down c_78_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_9_0 : PLift (cut 79 9 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_9_1 : PLift (rest 79 9 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_9 : Rows 79 9 10 := single (bind c_79_9_0.down c_79_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_20_0 : PLift (cut 79 20 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_20_1 : PLift (cut 79 20 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_20_2 : PLift (cut 79 20 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_20_3 : PLift (cut 79 20 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_20_4 : PLift (rest 79 20 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_20 : Rows 79 20 21 := single (bind c_79_20_0.down (bind c_79_20_1.down (bind c_79_20_2.down (bind c_79_20_3.down c_79_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_54_0 : PLift (cut 79 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_79_54_1 : PLift (rest 79 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_79_54 : Rows 79 54 55 := single (bind c_79_54_0.down c_79_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_1_0 : PLift (cut 80 1 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_1_1 : PLift (rest 80 1 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_1 : Rows 80 1 2 := single (bind c_80_1_0.down c_80_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_17_0 : PLift (cut 80 17 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_17_1 : PLift (cut 80 17 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_17_2 : PLift (cut 80 17 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_17_3 : PLift (rest 80 17 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_17 : Rows 80 17 18 := single (bind c_80_17_0.down (bind c_80_17_1.down (bind c_80_17_2.down c_80_17_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_22_0 : PLift (cut 80 22 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_22_1 : PLift (cut 80 22 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_22_2 : PLift (cut 80 22 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_22_3 : PLift (cut 80 22 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_22_4 : PLift (rest 80 22 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_22 : Rows 80 22 23 := single (bind c_80_22_0.down (bind c_80_22_1.down (bind c_80_22_2.down (bind c_80_22_3.down c_80_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_39 : PLift (many 80 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_80_39 : Rows 80 39 40 := block c_80_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_40_0 : PLift (cut 80 40 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_40_1 : PLift (rest 80 40 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_80_40 : Rows 80 40 41 := single (bind c_80_40_0.down c_80_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_80_51 : PLift (many 80 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_80_51 : Rows 80 51 52 := block c_80_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_14_0 : PLift (cut 81 14 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_14_1 : PLift (cut 81 14 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_14_2 : PLift (cut 81 14 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_14_3 : PLift (rest 81 14 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_14 : Rows 81 14 15 := single (bind c_81_14_0.down (bind c_81_14_1.down (bind c_81_14_2.down c_81_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_20_0 : PLift (cut 81 20 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_20_1 : PLift (rest 81 20 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_20 : Rows 81 20 21 := single (bind c_81_20_0.down c_81_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_26_0 : PLift (cut 81 26 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_26_1 : PLift (cut 81 26 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_26_2 : PLift (cut 81 26 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_26_3 : PLift (cut 81 26 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_26_4 : PLift (cut 81 26 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_26_5 : PLift (cut 81 26 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_26_6 : PLift (rest 81 26 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_26 : Rows 81 26 27 := single (bind c_81_26_0.down (bind c_81_26_1.down (bind c_81_26_2.down (bind c_81_26_3.down (bind c_81_26_4.down (bind c_81_26_5.down c_81_26_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_27_0 : PLift (cut 81 27 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_27_1 : PLift (cut 81 27 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_27_2 : PLift (rest 81 27 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_27 : Rows 81 27 28 := single (bind c_81_27_0.down (bind c_81_27_1.down c_81_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_39 : PLift (many 81 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_81_39 : Rows 81 39 40 := block c_81_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_57_0 : PLift (cut 81 57 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_57_1 : PLift (rest 81 57 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_57 : Rows 81 57 58 := single (bind c_81_57_0.down c_81_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_61_0 : PLift (cut 81 61 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_61_1 : PLift (cut 81 61 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_81_61_2 : PLift (rest 81 61 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_81_61 : Rows 81 61 62 := single (bind c_81_61_0.down (bind c_81_61_1.down c_81_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_82_57 : PLift (many 82 57 33 = true) := ⟨batched (by decide +kernel)⟩
theorem r_82_57 : Rows 82 57 90 := block c_82_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_5_0 : PLift (cut 83 5 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_5_1 : PLift (cut 83 5 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_5_2 : PLift (rest 83 5 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_5 : Rows 83 5 6 := single (bind c_83_5_0.down (bind c_83_5_1.down c_83_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_6 : PLift (many 83 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_83_6 : Rows 83 6 7 := block c_83_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_13_0 : PLift (cut 83 13 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_13_1 : PLift (rest 83 13 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_13 : Rows 83 13 14 := single (bind c_83_13_0.down c_83_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_48_0 : PLift (cut 83 48 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_83_48_1 : PLift (rest 83 48 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_83_48 : Rows 83 48 49 := single (bind c_83_48_0.down c_83_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_5 : PLift (many 84 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_84_5 : Rows 84 5 6 := block c_84_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_15_0 : PLift (cut 84 15 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_15_1 : PLift (rest 84 15 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_15 : Rows 84 15 16 := single (bind c_84_15_0.down c_84_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_28_0 : PLift (cut 84 28 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_28_1 : PLift (cut 84 28 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_28_2 : PLift (cut 84 28 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_84_28_3 : PLift (rest 84 28 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_84_28 : Rows 84 28 29 := single (bind c_84_28_0.down (bind c_84_28_1.down (bind c_84_28_2.down c_84_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_3_0 : PLift (cut 85 3 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_3_1 : PLift (cut 85 3 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_3_2 : PLift (rest 85 3 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_3 : Rows 85 3 4 := single (bind c_85_3_0.down (bind c_85_3_1.down c_85_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_14_0 : PLift (cut 85 14 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_14_1 : PLift (cut 85 14 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_14_2 : PLift (cut 85 14 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_14_3 : PLift (rest 85 14 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_14 : Rows 85 14 15 := single (bind c_85_14_0.down (bind c_85_14_1.down (bind c_85_14_2.down c_85_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_29 : PLift (many 85 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_29 : Rows 85 29 30 := block c_85_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_44_0 : PLift (cut 85 44 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_44_1 : PLift (cut 85 44 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_44_2 : PLift (rest 85 44 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_85_44 : Rows 85 44 45 := single (bind c_85_44_0.down (bind c_85_44_1.down c_85_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_85_52 : PLift (many 85 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_85_52 : Rows 85 52 53 := block c_85_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_44_0 : PLift (cut 86 44 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_44_1 : PLift (cut 86 44 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_44_2 : PLift (cut 86 44 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_44_3 : PLift (cut 86 44 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_44_4 : PLift (cut 86 44 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_86_44_5 : PLift (rest 86 44 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_86_44 : Rows 86 44 45 := single (bind c_86_44_0.down (bind c_86_44_1.down (bind c_86_44_2.down (bind c_86_44_3.down (bind c_86_44_4.down c_86_44_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_54 : PLift (many 87 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_87_54 : Rows 87 54 55 := block c_87_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_62_0 : PLift (cut 87 62 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_87_62_1 : PLift (rest 87 62 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_87_62 : Rows 87 62 63 := single (bind c_87_62_0.down c_87_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_15_0 : PLift (cut 88 15 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_15_1 : PLift (rest 88 15 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_15 : Rows 88 15 16 := single (bind c_88_15_0.down c_88_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_18_0 : PLift (cut 88 18 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_18_1 : PLift (rest 88 18 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_18 : Rows 88 18 19 := single (bind c_88_18_0.down c_88_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_47 : PLift (many 88 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_88_47 : Rows 88 47 48 := block c_88_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_53_0 : PLift (cut 88 53 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_53_1 : PLift (cut 88 53 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_53_2 : PLift (rest 88 53 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_53 : Rows 88 53 54 := single (bind c_88_53_0.down (bind c_88_53_1.down c_88_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_56_0 : PLift (cut 88 56 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_88_56_1 : PLift (rest 88 56 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_88_56 : Rows 88 56 57 := single (bind c_88_56_0.down c_88_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_5_0 : PLift (cut 89 5 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_5_1 : PLift (cut 89 5 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_5_2 : PLift (rest 89 5 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_5 : Rows 89 5 6 := single (bind c_89_5_0.down (bind c_89_5_1.down c_89_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_6_0 : PLift (cut 89 6 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_6_1 : PLift (cut 89 6 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_6_2 : PLift (cut 89 6 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_6_3 : PLift (rest 89 6 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_6 : Rows 89 6 7 := single (bind c_89_6_0.down (bind c_89_6_1.down (bind c_89_6_2.down c_89_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_17_0 : PLift (cut 89 17 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_17_1 : PLift (cut 89 17 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_17_2 : PLift (cut 89 17 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_17_3 : PLift (cut 89 17 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_17_4 : PLift (cut 89 17 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_17_5 : PLift (rest 89 17 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_17 : Rows 89 17 18 := single (bind c_89_17_0.down (bind c_89_17_1.down (bind c_89_17_2.down (bind c_89_17_3.down (bind c_89_17_4.down c_89_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_36_0 : PLift (cut 89 36 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_36_1 : PLift (cut 89 36 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_36_2 : PLift (rest 89 36 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_36 : Rows 89 36 37 := single (bind c_89_36_0.down (bind c_89_36_1.down c_89_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_41 : PLift (many 89 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_89_41 : Rows 89 41 42 := block c_89_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_45_0 : PLift (cut 89 45 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_45_1 : PLift (cut 89 45 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_45_2 : PLift (rest 89 45 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_89_45 : Rows 89 45 46 := single (bind c_89_45_0.down (bind c_89_45_1.down c_89_45_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_50 : PLift (many 89 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_89_50 : Rows 89 50 51 := block c_89_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_89_62 : PLift (many 89 62 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_89_62 : Rows 89 62 63 := block c_89_62.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_4 : PLift (many 90 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_90_4 : Rows 90 4 5 := block c_90_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_11_0 : PLift (cut 90 11 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_11_1 : PLift (rest 90 11 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_11 : Rows 90 11 12 := single (bind c_90_11_0.down c_90_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_22_0 : PLift (cut 90 22 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_22_1 : PLift (cut 90 22 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_22_2 : PLift (cut 90 22 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_22_3 : PLift (cut 90 22 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_22_4 : PLift (cut 90 22 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_22_5 : PLift (rest 90 22 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_22 : Rows 90 22 23 := single (bind c_90_22_0.down (bind c_90_22_1.down (bind c_90_22_2.down (bind c_90_22_3.down (bind c_90_22_4.down c_90_22_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_25_0 : PLift (cut 90 25 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_25_1 : PLift (rest 90 25 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_25 : Rows 90 25 26 := single (bind c_90_25_0.down c_90_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_34_0 : PLift (cut 90 34 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_34_1 : PLift (rest 90 34 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_34 : Rows 90 34 35 := single (bind c_90_34_0.down c_90_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_40 : PLift (many 90 40 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_90_40 : Rows 90 40 43 := block c_90_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_57_0 : PLift (cut 90 57 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_90_57_1 : PLift (rest 90 57 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_90_57 : Rows 90 57 58 := single (bind c_90_57_0.down c_90_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_1_0 : PLift (cut 91 1 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_1_1 : PLift (cut 91 1 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_1_2 : PLift (cut 91 1 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_1_3 : PLift (rest 91 1 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_1 : Rows 91 1 2 := single (bind c_91_1_0.down (bind c_91_1_1.down (bind c_91_1_2.down c_91_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_8_0 : PLift (cut 91 8 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_8_1 : PLift (rest 91 8 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_8 : Rows 91 8 9 := single (bind c_91_8_0.down c_91_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_11_0 : PLift (cut 91 11 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_11_1 : PLift (rest 91 11 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_11 : Rows 91 11 12 := single (bind c_91_11_0.down c_91_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_15_0 : PLift (cut 91 15 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_15_1 : PLift (rest 91 15 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_15 : Rows 91 15 16 := single (bind c_91_15_0.down c_91_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_19_0 : PLift (cut 91 19 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_19_1 : PLift (cut 91 19 1 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_19_2 : PLift (cut 91 19 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_19_3 : PLift (cut 91 19 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_19_4 : PLift (rest 91 19 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_19 : Rows 91 19 20 := single (bind c_91_19_0.down (bind c_91_19_1.down (bind c_91_19_2.down (bind c_91_19_3.down c_91_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_20_0 : PLift (cut 91 20 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_20_1 : PLift (cut 91 20 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_20_2 : PLift (cut 91 20 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_20_3 : PLift (cut 91 20 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_20_4 : PLift (rest 91 20 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_20 : Rows 91 20 21 := single (bind c_91_20_0.down (bind c_91_20_1.down (bind c_91_20_2.down (bind c_91_20_3.down c_91_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_26_0 : PLift (cut 91 26 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_26_1 : PLift (cut 91 26 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_26_2 : PLift (rest 91 26 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_26 : Rows 91 26 27 := single (bind c_91_26_0.down (bind c_91_26_1.down c_91_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_37_0 : PLift (cut 91 37 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_37_1 : PLift (rest 91 37 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_37 : Rows 91 37 38 := single (bind c_91_37_0.down c_91_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_39 : PLift (many 91 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_39 : Rows 91 39 40 := block c_91_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_43 : PLift (many 91 43 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_43 : Rows 91 43 45 := block c_91_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_50_0 : PLift (cut 91 50 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_50_1 : PLift (cut 91 50 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_50_2 : PLift (cut 91 50 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_50_3 : PLift (rest 91 50 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_50 : Rows 91 50 51 := single (bind c_91_50_0.down (bind c_91_50_1.down (bind c_91_50_2.down c_91_50_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_57 : PLift (many 91 57 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_57 : Rows 91 57 59 := block c_91_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_59_0 : PLift (cut 91 59 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_59_1 : PLift (cut 91 59 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_59_2 : PLift (rest 91 59 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_91_59 : Rows 91 59 60 := single (bind c_91_59_0.down (bind c_91_59_1.down c_91_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_91_64 : PLift (many 91 64 30 = true) := ⟨batched (by decide +kernel)⟩
theorem r_91_64 : Rows 91 64 94 := block c_91_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_1_0 : PLift (cut 92 1 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_92_1_1 : PLift (rest 92 1 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_92_1 : Rows 92 1 2 := single (bind c_92_1_0.down c_92_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_1 : PLift (many 93 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_1 : Rows 93 1 2 := block c_93_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_8 : PLift (many 93 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_8 : Rows 93 8 9 := block c_93_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_0 : PLift (cut 93 22 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_1 : PLift (cut 93 22 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_2 : PLift (cut 93 22 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_3 : PLift (cut 93 22 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_4 : PLift (cut 93 22 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_5 : PLift (cut 93 22 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_6 : PLift (cut 93 22 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_22_7 : PLift (rest 93 22 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_93_22 : Rows 93 22 23 := single (bind c_93_22_0.down (bind c_93_22_1.down (bind c_93_22_2.down (bind c_93_22_3.down (bind c_93_22_4.down (bind c_93_22_5.down (bind c_93_22_6.down c_93_22_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_93_29 : PLift (many 93 29 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_93_29 : Rows 93 29 31 := block c_93_29.down

end KThree.SupportBatch3
