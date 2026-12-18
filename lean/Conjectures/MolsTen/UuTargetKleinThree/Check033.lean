import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_15_0 : PLift (cut 34 15 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_15_1 : PLift (rest 34 15 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_15 : Rows 34 15 16 := single (bind c_34_15_0.down c_34_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_17_0 : PLift (cut 34 17 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_17_1 : PLift (cut 34 17 18 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_17_2 : PLift (rest 34 17 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_17 : Rows 34 17 18 := single (bind c_34_17_0.down (bind c_34_17_1.down c_34_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_20_0 : PLift (cut 34 20 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_20_1 : PLift (cut 34 20 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_20_2 : PLift (cut 34 20 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_20_3 : PLift (cut 34 20 30 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_20_4 : PLift (rest 34 20 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_20 : Rows 34 20 21 := single (bind c_34_20_0.down (bind c_34_20_1.down (bind c_34_20_2.down (bind c_34_20_3.down c_34_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_27_0 : PLift (cut 34 27 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_27_1 : PLift (cut 34 27 15 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_27_2 : PLift (rest 34 27 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_27 : Rows 34 27 28 := single (bind c_34_27_0.down (bind c_34_27_1.down c_34_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_46 : PLift (many 34 46 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_46 : Rows 34 46 48 := block c_34_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_49_0 : PLift (cut 34 49 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_49_1 : PLift (cut 34 49 5 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_49_2 : PLift (rest 34 49 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_49 : Rows 34 49 50 := single (bind c_34_49_0.down (bind c_34_49_1.down c_34_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_0 : PLift (cut 34 72 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_1 : PLift (cut 34 72 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_2 : PLift (cut 34 72 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_3 : PLift (cut 34 72 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_4 : PLift (cut 34 72 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_5 : PLift (cut 34 72 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_6 : PLift (cut 34 72 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_72_7 : PLift (rest 34 72 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_72 : Rows 34 72 73 := single (bind c_34_72_0.down (bind c_34_72_1.down (bind c_34_72_2.down (bind c_34_72_3.down (bind c_34_72_4.down (bind c_34_72_5.down (bind c_34_72_6.down c_34_72_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_73_0 : PLift (cut 34 73 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_73_1 : PLift (cut 34 73 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_73_2 : PLift (cut 34 73 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_73_3 : PLift (cut 34 73 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_73_4 : PLift (rest 34 73 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_73 : Rows 34 73 74 := single (bind c_34_73_0.down (bind c_34_73_1.down (bind c_34_73_2.down (bind c_34_73_3.down c_34_73_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_77 : PLift (many 34 77 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_77 : Rows 34 77 79 := block c_34_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_7_0 : PLift (cut 35 7 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_7_1 : PLift (cut 35 7 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_7_2 : PLift (rest 35 7 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_7 : Rows 35 7 8 := single (bind c_35_7_0.down (bind c_35_7_1.down c_35_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_17_0 : PLift (cut 35 17 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_17_1 : PLift (cut 35 17 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_17_2 : PLift (cut 35 17 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_17_3 : PLift (cut 35 17 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_17_4 : PLift (cut 35 17 35 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_17_5 : PLift (rest 35 17 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_17 : Rows 35 17 18 := single (bind c_35_17_0.down (bind c_35_17_1.down (bind c_35_17_2.down (bind c_35_17_3.down (bind c_35_17_4.down c_35_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_35_0 : PLift (cut 35 35 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_35_1 : PLift (cut 35 35 27 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_35_2 : PLift (rest 35 35 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_35 : Rows 35 35 36 := single (bind c_35_35_0.down (bind c_35_35_1.down c_35_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_42_0 : PLift (cut 35 42 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_42_1 : PLift (rest 35 42 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_42 : Rows 35 42 43 := single (bind c_35_42_0.down c_35_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_78_0 : PLift (cut 35 78 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_78_1 : PLift (rest 35 78 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_78 : Rows 35 78 79 := single (bind c_35_78_0.down c_35_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_81 : PLift (many 35 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_81 : Rows 35 81 82 := block c_35_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_4_0 : PLift (cut 36 4 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_4_1 : PLift (rest 36 4 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_4 : Rows 36 4 5 := single (bind c_36_4_0.down c_36_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_47_0 : PLift (cut 36 47 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_47_1 : PLift (cut 36 47 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_47_2 : PLift (rest 36 47 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_47 : Rows 36 47 48 := single (bind c_36_47_0.down (bind c_36_47_1.down c_36_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_59_0 : PLift (cut 36 59 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_59_1 : PLift (cut 36 59 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_59_2 : PLift (cut 36 59 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_59_3 : PLift (rest 36 59 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_59 : Rows 36 59 60 := single (bind c_36_59_0.down (bind c_36_59_1.down (bind c_36_59_2.down c_36_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_60_0 : PLift (cut 36 60 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_60_1 : PLift (cut 36 60 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_60_2 : PLift (cut 36 60 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_60_3 : PLift (cut 36 60 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_60_4 : PLift (cut 36 60 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_60_5 : PLift (cut 36 60 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_60_6 : PLift (rest 36 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_60 : Rows 36 60 61 := single (bind c_36_60_0.down (bind c_36_60_1.down (bind c_36_60_2.down (bind c_36_60_3.down (bind c_36_60_4.down (bind c_36_60_5.down c_36_60_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_70_0 : PLift (cut 36 70 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_70_1 : PLift (cut 36 70 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_70_2 : PLift (cut 36 70 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_70_3 : PLift (cut 36 70 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_70_4 : PLift (cut 36 70 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_70_5 : PLift (rest 36 70 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_70 : Rows 36 70 71 := single (bind c_36_70_0.down (bind c_36_70_1.down (bind c_36_70_2.down (bind c_36_70_3.down (bind c_36_70_4.down c_36_70_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_76_0 : PLift (cut 36 76 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_76_1 : PLift (cut 36 76 13 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_76_2 : PLift (rest 36 76 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_76 : Rows 36 76 77 := single (bind c_36_76_0.down (bind c_36_76_1.down c_36_76_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_88 : PLift (many 36 88 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_88 : Rows 36 88 91 := block c_36_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_91 : PLift (many 36 91 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_91 : Rows 36 91 93 := block c_36_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_107 : PLift (many 36 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_107 : Rows 36 107 108 := block c_36_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_111 : PLift (many 36 111 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_111 : Rows 36 111 113 := block c_36_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_115 : PLift (many 36 115 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_115 : Rows 36 115 150 := block c_36_115.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_10_0 : PLift (cut 37 10 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_10_1 : PLift (cut 37 10 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_10_2 : PLift (cut 37 10 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_10_3 : PLift (cut 37 10 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_10_4 : PLift (cut 37 10 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_10_5 : PLift (rest 37 10 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_10 : Rows 37 10 11 := single (bind c_37_10_0.down (bind c_37_10_1.down (bind c_37_10_2.down (bind c_37_10_3.down (bind c_37_10_4.down c_37_10_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_0 : PLift (cut 37 11 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_1 : PLift (cut 37 11 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_2 : PLift (cut 37 11 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_3 : PLift (cut 37 11 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_4 : PLift (cut 37 11 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_5 : PLift (cut 37 11 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_6 : PLift (cut 37 11 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_11_7 : PLift (rest 37 11 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_11 : Rows 37 11 12 := single (bind c_37_11_0.down (bind c_37_11_1.down (bind c_37_11_2.down (bind c_37_11_3.down (bind c_37_11_4.down (bind c_37_11_5.down (bind c_37_11_6.down c_37_11_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_45_0 : PLift (cut 37 45 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_45_1 : PLift (cut 37 45 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_45_2 : PLift (cut 37 45 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_45_3 : PLift (cut 37 45 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_45_4 : PLift (rest 37 45 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_45 : Rows 37 45 46 := single (bind c_37_45_0.down (bind c_37_45_1.down (bind c_37_45_2.down (bind c_37_45_3.down c_37_45_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_46_0 : PLift (cut 37 46 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_46_1 : PLift (cut 37 46 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_46_2 : PLift (cut 37 46 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_46_3 : PLift (cut 37 46 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_46_4 : PLift (rest 37 46 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_46 : Rows 37 46 47 := single (bind c_37_46_0.down (bind c_37_46_1.down (bind c_37_46_2.down (bind c_37_46_3.down c_37_46_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_55_0 : PLift (cut 37 55 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_55_1 : PLift (cut 37 55 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_55_2 : PLift (cut 37 55 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_55_3 : PLift (rest 37 55 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_55 : Rows 37 55 56 := single (bind c_37_55_0.down (bind c_37_55_1.down (bind c_37_55_2.down c_37_55_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_0 : PLift (cut 37 56 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_1 : PLift (cut 37 56 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_2 : PLift (cut 37 56 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_3 : PLift (cut 37 56 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_4 : PLift (cut 37 56 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_5 : PLift (cut 37 56 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_6 : PLift (cut 37 56 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_7 : PLift (cut 37 56 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_56_8 : PLift (rest 37 56 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_56 : Rows 37 56 57 := single (bind c_37_56_0.down (bind c_37_56_1.down (bind c_37_56_2.down (bind c_37_56_3.down (bind c_37_56_4.down (bind c_37_56_5.down (bind c_37_56_6.down (bind c_37_56_7.down c_37_56_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_57_0 : PLift (cut 37 57 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_57_1 : PLift (cut 37 57 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_57_2 : PLift (cut 37 57 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_57_3 : PLift (cut 37 57 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_57_4 : PLift (rest 37 57 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_57 : Rows 37 57 58 := single (bind c_37_57_0.down (bind c_37_57_1.down (bind c_37_57_2.down (bind c_37_57_3.down c_37_57_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_0 : PLift (cut 37 64 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_1 : PLift (cut 37 64 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_2 : PLift (cut 37 64 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_3 : PLift (cut 37 64 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_4 : PLift (cut 37 64 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_5 : PLift (cut 37 64 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_6 : PLift (cut 37 64 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_64_7 : PLift (rest 37 64 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_64 : Rows 37 64 65 := single (bind c_37_64_0.down (bind c_37_64_1.down (bind c_37_64_2.down (bind c_37_64_3.down (bind c_37_64_4.down (bind c_37_64_5.down (bind c_37_64_6.down c_37_64_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_83_0 : PLift (cut 37 83 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_83_1 : PLift (cut 37 83 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_83_2 : PLift (rest 37 83 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_83 : Rows 37 83 84 := single (bind c_37_83_0.down (bind c_37_83_1.down c_37_83_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_88_0 : PLift (cut 37 88 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_88_1 : PLift (rest 37 88 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_88 : Rows 37 88 89 := single (bind c_37_88_0.down c_37_88_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_95 : PLift (many 37 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_95 : Rows 37 95 96 := block c_37_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_114 : PLift (many 37 114 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_114 : Rows 37 114 152 := block c_37_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_3_0 : PLift (cut 38 3 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_3_1 : PLift (cut 38 3 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_3_2 : PLift (cut 38 3 22 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_3_3 : PLift (rest 38 3 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_3 : Rows 38 3 4 := single (bind c_38_3_0.down (bind c_38_3_1.down (bind c_38_3_2.down c_38_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_0 : PLift (cut 38 9 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_1 : PLift (cut 38 9 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_2 : PLift (cut 38 9 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_3 : PLift (cut 38 9 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_4 : PLift (cut 38 9 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_5 : PLift (cut 38 9 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_6 : PLift (cut 38 9 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_7 : PLift (cut 38 9 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_8 : PLift (cut 38 9 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_9_9 : PLift (rest 38 9 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_9 : Rows 38 9 10 := single (bind c_38_9_0.down (bind c_38_9_1.down (bind c_38_9_2.down (bind c_38_9_3.down (bind c_38_9_4.down (bind c_38_9_5.down (bind c_38_9_6.down (bind c_38_9_7.down (bind c_38_9_8.down c_38_9_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_24_0 : PLift (cut 38 24 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_24_1 : PLift (cut 38 24 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_24_2 : PLift (cut 38 24 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_24_3 : PLift (cut 38 24 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_24_4 : PLift (cut 38 24 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_24_5 : PLift (cut 38 24 39 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_24_6 : PLift (rest 38 24 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_24 : Rows 38 24 25 := single (bind c_38_24_0.down (bind c_38_24_1.down (bind c_38_24_2.down (bind c_38_24_3.down (bind c_38_24_4.down (bind c_38_24_5.down c_38_24_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_47 : PLift (many 38 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_47 : Rows 38 47 48 := block c_38_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_0 : PLift (cut 38 72 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_1 : PLift (cut 38 72 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_2 : PLift (cut 38 72 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_3 : PLift (cut 38 72 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_4 : PLift (cut 38 72 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_5 : PLift (cut 38 72 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_6 : PLift (cut 38 72 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_72_7 : PLift (rest 38 72 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_72 : Rows 38 72 73 := single (bind c_38_72_0.down (bind c_38_72_1.down (bind c_38_72_2.down (bind c_38_72_3.down (bind c_38_72_4.down (bind c_38_72_5.down (bind c_38_72_6.down c_38_72_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_88 : PLift (many 38 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_88 : Rows 38 88 89 := block c_38_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_95 : PLift (many 38 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_95 : Rows 38 95 96 := block c_38_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_0 : PLift (cut 39 14 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_1 : PLift (cut 39 14 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_2 : PLift (cut 39 14 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_3 : PLift (cut 39 14 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_4 : PLift (cut 39 14 21 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_5 : PLift (cut 39 14 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_6 : PLift (cut 39 14 32 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_7 : PLift (cut 39 14 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_8 : PLift (cut 39 14 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_9 : PLift (cut 39 14 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_14_10 : PLift (rest 39 14 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_14 : Rows 39 14 15 := single (bind c_39_14_0.down (bind c_39_14_1.down (bind c_39_14_2.down (bind c_39_14_3.down (bind c_39_14_4.down (bind c_39_14_5.down (bind c_39_14_6.down (bind c_39_14_7.down (bind c_39_14_8.down (bind c_39_14_9.down c_39_14_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_32_0 : PLift (cut 39 32 0 42 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_32_1 : PLift (rest 39 32 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_32 : Rows 39 32 33 := single (bind c_39_32_0.down c_39_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_40 : PLift (many 39 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_40 : Rows 39 40 41 := block c_39_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_42 : PLift (many 39 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_42 : Rows 39 42 43 := block c_39_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_43 : PLift (many 39 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_43 : Rows 39 43 44 := block c_39_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_83 : PLift (many 39 83 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_83 : Rows 39 83 88 := block c_39_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_88 : PLift (many 39 88 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_88 : Rows 39 88 90 := block c_39_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_90 : PLift (many 39 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_90 : Rows 39 90 92 := block c_39_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_99_0 : PLift (cut 39 99 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_99_1 : PLift (rest 39 99 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_99 : Rows 39 99 100 := single (bind c_39_99_0.down c_39_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_104_0 : PLift (cut 39 104 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_104_1 : PLift (cut 39 104 3 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_104_2 : PLift (cut 39 104 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_104_3 : PLift (rest 39 104 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_104 : Rows 39 104 105 := single (bind c_39_104_0.down (bind c_39_104_1.down (bind c_39_104_2.down c_39_104_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_10_0 : PLift (cut 40 10 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_10_1 : PLift (rest 40 10 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_10 : Rows 40 10 11 := single (bind c_40_10_0.down c_40_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_34_0 : PLift (cut 40 34 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_34_1 : PLift (cut 40 34 24 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_34_2 : PLift (cut 40 34 45 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_34_3 : PLift (rest 40 34 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_34 : Rows 40 34 35 := single (bind c_40_34_0.down (bind c_40_34_1.down (bind c_40_34_2.down c_40_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_37_0 : PLift (cut 40 37 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_37_1 : PLift (cut 40 37 30 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_37_2 : PLift (rest 40 37 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_37 : Rows 40 37 38 := single (bind c_40_37_0.down (bind c_40_37_1.down c_40_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_57_0 : PLift (cut 40 57 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_57_1 : PLift (rest 40 57 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_57 : Rows 40 57 58 := single (bind c_40_57_0.down c_40_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_75_0 : PLift (cut 40 75 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_75_1 : PLift (cut 40 75 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_75_2 : PLift (cut 40 75 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_75_3 : PLift (rest 40 75 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_75 : Rows 40 75 76 := single (bind c_40_75_0.down (bind c_40_75_1.down (bind c_40_75_2.down c_40_75_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_108_0 : PLift (cut 40 108 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_108_1 : PLift (rest 40 108 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_108 : Rows 40 108 109 := single (bind c_40_108_0.down c_40_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_116_0 : PLift (cut 40 116 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_116_1 : PLift (rest 40 116 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_116 : Rows 40 116 117 := single (bind c_40_116_0.down c_40_116_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_2_0 : PLift (cut 41 2 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_2_1 : PLift (rest 41 2 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_2 : Rows 41 2 3 := single (bind c_41_2_0.down c_41_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_7_0 : PLift (cut 41 7 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_7_1 : PLift (cut 41 7 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_7_2 : PLift (rest 41 7 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_7 : Rows 41 7 8 := single (bind c_41_7_0.down (bind c_41_7_1.down c_41_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_18_0 : PLift (cut 41 18 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_18_1 : PLift (rest 41 18 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_18 : Rows 41 18 19 := single (bind c_41_18_0.down c_41_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_22_0 : PLift (cut 41 22 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_22_1 : PLift (cut 41 22 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_22_2 : PLift (cut 41 22 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_22_3 : PLift (rest 41 22 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_22 : Rows 41 22 23 := single (bind c_41_22_0.down (bind c_41_22_1.down (bind c_41_22_2.down c_41_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_51 : PLift (many 41 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_51 : Rows 41 51 52 := block c_41_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_66_0 : PLift (cut 41 66 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_66_1 : PLift (cut 41 66 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_66_2 : PLift (cut 41 66 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_66_3 : PLift (cut 41 66 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_66_4 : PLift (cut 41 66 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_66_5 : PLift (rest 41 66 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_66 : Rows 41 66 67 := single (bind c_41_66_0.down (bind c_41_66_1.down (bind c_41_66_2.down (bind c_41_66_3.down (bind c_41_66_4.down c_41_66_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_68_0 : PLift (cut 41 68 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_68_1 : PLift (cut 41 68 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_68_2 : PLift (rest 41 68 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_68 : Rows 41 68 69 := single (bind c_41_68_0.down (bind c_41_68_1.down c_41_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_28_0 : PLift (cut 42 28 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_28_1 : PLift (cut 42 28 26 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_28_2 : PLift (cut 42 28 40 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_28_3 : PLift (rest 42 28 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_28 : Rows 42 28 29 := single (bind c_42_28_0.down (bind c_42_28_1.down (bind c_42_28_2.down c_42_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_52 : PLift (many 42 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_52 : Rows 42 52 53 := block c_42_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_59_0 : PLift (cut 42 59 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_59_1 : PLift (rest 42 59 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_59 : Rows 42 59 60 := single (bind c_42_59_0.down c_42_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_64_0 : PLift (cut 42 64 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_64_1 : PLift (rest 42 64 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_64 : Rows 42 64 65 := single (bind c_42_64_0.down c_42_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_69_0 : PLift (cut 42 69 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_69_1 : PLift (rest 42 69 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_69 : Rows 42 69 70 := single (bind c_42_69_0.down c_42_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_106_0 : PLift (cut 42 106 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_106_1 : PLift (rest 42 106 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_106 : Rows 42 106 107 := single (bind c_42_106_0.down c_42_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_28_0 : PLift (cut 43 28 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_28_1 : PLift (cut 43 28 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_28_2 : PLift (cut 43 28 30 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_28_3 : PLift (cut 43 28 40 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_28_4 : PLift (rest 43 28 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_28 : Rows 43 28 29 := single (bind c_43_28_0.down (bind c_43_28_1.down (bind c_43_28_2.down (bind c_43_28_3.down c_43_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_31_0 : PLift (cut 43 31 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_31_1 : PLift (cut 43 31 13 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_31_2 : PLift (cut 43 31 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_31_3 : PLift (rest 43 31 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_31 : Rows 43 31 32 := single (bind c_43_31_0.down (bind c_43_31_1.down (bind c_43_31_2.down c_43_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_32_0 : PLift (cut 43 32 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_32_1 : PLift (cut 43 32 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_32_2 : PLift (cut 43 32 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_32_3 : PLift (cut 43 32 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_32_4 : PLift (rest 43 32 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_32 : Rows 43 32 33 := single (bind c_43_32_0.down (bind c_43_32_1.down (bind c_43_32_2.down (bind c_43_32_3.down c_43_32_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_33_0 : PLift (cut 43 33 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_33_1 : PLift (cut 43 33 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_33_2 : PLift (cut 43 33 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_33_3 : PLift (cut 43 33 26 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_33_4 : PLift (rest 43 33 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_33 : Rows 43 33 34 := single (bind c_43_33_0.down (bind c_43_33_1.down (bind c_43_33_2.down (bind c_43_33_3.down c_43_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_42_0 : PLift (cut 43 42 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_42_1 : PLift (cut 43 42 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_42_2 : PLift (rest 43 42 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_42 : Rows 43 42 43 := single (bind c_43_42_0.down (bind c_43_42_1.down c_43_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_53_0 : PLift (cut 43 53 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_53_1 : PLift (rest 43 53 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_53 : Rows 43 53 54 := single (bind c_43_53_0.down c_43_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_112 : PLift (many 43 112 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_112 : Rows 43 112 113 := block c_43_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_5_0 : PLift (cut 44 5 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_5_1 : PLift (rest 44 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_5 : Rows 44 5 6 := single (bind c_44_5_0.down c_44_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_22_0 : PLift (cut 44 22 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_22_1 : PLift (cut 44 22 8 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_22_2 : PLift (rest 44 22 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_22 : Rows 44 22 23 := single (bind c_44_22_0.down (bind c_44_22_1.down c_44_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_38_0 : PLift (cut 44 38 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_38_1 : PLift (cut 44 38 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_38_2 : PLift (cut 44 38 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_38_3 : PLift (cut 44 38 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_38_4 : PLift (cut 44 38 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_38_5 : PLift (rest 44 38 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_38 : Rows 44 38 39 := single (bind c_44_38_0.down (bind c_44_38_1.down (bind c_44_38_2.down (bind c_44_38_3.down (bind c_44_38_4.down c_44_38_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_59_0 : PLift (cut 44 59 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_59_1 : PLift (cut 44 59 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_59_2 : PLift (rest 44 59 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_59 : Rows 44 59 60 := single (bind c_44_59_0.down (bind c_44_59_1.down c_44_59_2.down))

end KThree.SupportBatch3
