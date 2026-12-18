import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_2_0 : PLift (cut 34 2 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_2_1 : PLift (cut 34 2 23 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_2_2 : PLift (rest 34 2 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_2 : Rows 34 2 3 := single (bind c_34_2_0.down (bind c_34_2_1.down c_34_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_16_0 : PLift (cut 34 16 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_16_1 : PLift (cut 34 16 11 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_16_2 : PLift (cut 34 16 23 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_16_3 : PLift (rest 34 16 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_16 : Rows 34 16 17 := single (bind c_34_16_0.down (bind c_34_16_1.down (bind c_34_16_2.down c_34_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_33_0 : PLift (cut 34 33 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_33_1 : PLift (cut 34 33 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_33_2 : PLift (rest 34 33 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_33 : Rows 34 33 34 := single (bind c_34_33_0.down (bind c_34_33_1.down c_34_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_57_0 : PLift (cut 34 57 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_57_1 : PLift (rest 34 57 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_57 : Rows 34 57 58 := single (bind c_34_57_0.down c_34_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_93_0 : PLift (cut 34 93 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_93_1 : PLift (rest 34 93 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_93 : Rows 34 93 94 := single (bind c_34_93_0.down c_34_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_6 : PLift (many 35 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_6 : Rows 35 6 7 := block c_35_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_12 : PLift (many 35 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_12 : Rows 35 12 13 := block c_35_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_46_0 : PLift (cut 35 46 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_46_1 : PLift (rest 35 46 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_46 : Rows 35 46 47 := single (bind c_35_46_0.down c_35_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_55_0 : PLift (cut 35 55 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_55_1 : PLift (rest 35 55 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_55 : Rows 35 55 56 := single (bind c_35_55_0.down c_35_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_57_0 : PLift (cut 35 57 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_57_1 : PLift (cut 35 57 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_57_2 : PLift (cut 35 57 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_57_3 : PLift (cut 35 57 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_57_4 : PLift (cut 35 57 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_57_5 : PLift (rest 35 57 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_57 : Rows 35 57 58 := single (bind c_35_57_0.down (bind c_35_57_1.down (bind c_35_57_2.down (bind c_35_57_3.down (bind c_35_57_4.down c_35_57_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_68_0 : PLift (cut 35 68 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_68_1 : PLift (rest 35 68 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_68 : Rows 35 68 69 := single (bind c_35_68_0.down c_35_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_73_0 : PLift (cut 35 73 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_73_1 : PLift (cut 35 73 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_73_2 : PLift (cut 35 73 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_73_3 : PLift (cut 35 73 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_73_4 : PLift (cut 35 73 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_73_5 : PLift (rest 35 73 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_73 : Rows 35 73 74 := single (bind c_35_73_0.down (bind c_35_73_1.down (bind c_35_73_2.down (bind c_35_73_3.down (bind c_35_73_4.down c_35_73_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_85 : PLift (many 35 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_85 : Rows 35 85 86 := block c_35_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_92 : PLift (many 35 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_92 : Rows 35 92 93 := block c_35_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_111 : PLift (many 35 111 41 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_111 : Rows 35 111 152 := block c_35_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_23_0 : PLift (cut 36 23 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_23_1 : PLift (cut 36 23 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_23_2 : PLift (cut 36 23 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_23_3 : PLift (rest 36 23 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_23 : Rows 36 23 24 := single (bind c_36_23_0.down (bind c_36_23_1.down (bind c_36_23_2.down c_36_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_26_0 : PLift (cut 36 26 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_26_1 : PLift (cut 36 26 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_26_2 : PLift (cut 36 26 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_26_3 : PLift (cut 36 26 22 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_26_4 : PLift (rest 36 26 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_26 : Rows 36 26 27 := single (bind c_36_26_0.down (bind c_36_26_1.down (bind c_36_26_2.down (bind c_36_26_3.down c_36_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_30_0 : PLift (cut 36 30 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_30_1 : PLift (cut 36 30 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_30_2 : PLift (rest 36 30 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_30 : Rows 36 30 31 := single (bind c_36_30_0.down (bind c_36_30_1.down c_36_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_33_0 : PLift (cut 36 33 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_33_1 : PLift (cut 36 33 19 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_33_2 : PLift (rest 36 33 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_33 : Rows 36 33 34 := single (bind c_36_33_0.down (bind c_36_33_1.down c_36_33_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_43_0 : PLift (cut 36 43 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_43_1 : PLift (rest 36 43 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_43 : Rows 36 43 44 := single (bind c_36_43_0.down c_36_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_54_0 : PLift (cut 36 54 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_54_1 : PLift (rest 36 54 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_54 : Rows 36 54 55 := single (bind c_36_54_0.down c_36_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_73_0 : PLift (cut 36 73 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_73_1 : PLift (cut 36 73 4 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_73_2 : PLift (cut 36 73 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_73_3 : PLift (rest 36 73 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_73 : Rows 36 73 74 := single (bind c_36_73_0.down (bind c_36_73_1.down (bind c_36_73_2.down c_36_73_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_12_0 : PLift (cut 37 12 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_12_1 : PLift (cut 37 12 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_12_2 : PLift (cut 37 12 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_12_3 : PLift (cut 37 12 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_12_4 : PLift (cut 37 12 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_12_5 : PLift (cut 37 12 33 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_12_6 : PLift (rest 37 12 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_12 : Rows 37 12 13 := single (bind c_37_12_0.down (bind c_37_12_1.down (bind c_37_12_2.down (bind c_37_12_3.down (bind c_37_12_4.down (bind c_37_12_5.down c_37_12_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_0 : PLift (cut 37 15 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_1 : PLift (cut 37 15 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_2 : PLift (cut 37 15 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_3 : PLift (cut 37 15 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_4 : PLift (cut 37 15 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_5 : PLift (cut 37 15 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_6 : PLift (cut 37 15 24 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_7 : PLift (cut 37 15 36 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_8 : PLift (cut 37 15 42 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_9 : PLift (cut 37 15 46 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_15_10 : PLift (rest 37 15 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_15 : Rows 37 15 16 := single (bind c_37_15_0.down (bind c_37_15_1.down (bind c_37_15_2.down (bind c_37_15_3.down (bind c_37_15_4.down (bind c_37_15_5.down (bind c_37_15_6.down (bind c_37_15_7.down (bind c_37_15_8.down (bind c_37_15_9.down c_37_15_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_0 : PLift (cut 37 27 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_1 : PLift (cut 37 27 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_2 : PLift (cut 37 27 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_3 : PLift (cut 37 27 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_4 : PLift (cut 37 27 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_5 : PLift (cut 37 27 35 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_6 : PLift (cut 37 27 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_7 : PLift (cut 37 27 43 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_27_8 : PLift (rest 37 27 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_27 : Rows 37 27 28 := single (bind c_37_27_0.down (bind c_37_27_1.down (bind c_37_27_2.down (bind c_37_27_3.down (bind c_37_27_4.down (bind c_37_27_5.down (bind c_37_27_6.down (bind c_37_27_7.down c_37_27_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_29_0 : PLift (cut 37 29 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_29_1 : PLift (cut 37 29 13 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_29_2 : PLift (rest 37 29 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_29 : Rows 37 29 30 := single (bind c_37_29_0.down (bind c_37_29_1.down c_37_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_0 : PLift (cut 37 53 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_1 : PLift (cut 37 53 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_2 : PLift (cut 37 53 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_3 : PLift (cut 37 53 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_4 : PLift (cut 37 53 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_5 : PLift (cut 37 53 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_6 : PLift (cut 37 53 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_7 : PLift (cut 37 53 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_53_8 : PLift (rest 37 53 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_53 : Rows 37 53 54 := single (bind c_37_53_0.down (bind c_37_53_1.down (bind c_37_53_2.down (bind c_37_53_3.down (bind c_37_53_4.down (bind c_37_53_5.down (bind c_37_53_6.down (bind c_37_53_7.down c_37_53_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_54_0 : PLift (cut 37 54 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_54_1 : PLift (cut 37 54 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_54_2 : PLift (rest 37 54 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_54 : Rows 37 54 55 := single (bind c_37_54_0.down (bind c_37_54_1.down c_37_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_67_0 : PLift (cut 37 67 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_67_1 : PLift (cut 37 67 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_67_2 : PLift (cut 37 67 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_67_3 : PLift (cut 37 67 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_67_4 : PLift (cut 37 67 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_67_5 : PLift (rest 37 67 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_67 : Rows 37 67 68 := single (bind c_37_67_0.down (bind c_37_67_1.down (bind c_37_67_2.down (bind c_37_67_3.down (bind c_37_67_4.down c_37_67_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_84_0 : PLift (cut 37 84 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_84_1 : PLift (cut 37 84 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_84_2 : PLift (rest 37 84 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_84 : Rows 37 84 85 := single (bind c_37_84_0.down (bind c_37_84_1.down c_37_84_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_86_0 : PLift (cut 37 86 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_86_1 : PLift (cut 37 86 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_86_2 : PLift (rest 37 86 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_86 : Rows 37 86 87 := single (bind c_37_86_0.down (bind c_37_86_1.down c_37_86_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_92 : PLift (many 37 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_92 : Rows 37 92 93 := block c_37_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_96_0 : PLift (cut 37 96 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_96_1 : PLift (rest 37 96 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_96 : Rows 37 96 97 := single (bind c_37_96_0.down c_37_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_2_0 : PLift (cut 38 2 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_2_1 : PLift (cut 38 2 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_2_2 : PLift (cut 38 2 20 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_2_3 : PLift (rest 38 2 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_2 : Rows 38 2 3 := single (bind c_38_2_0.down (bind c_38_2_1.down (bind c_38_2_2.down c_38_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_12_0 : PLift (cut 38 12 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_12_1 : PLift (cut 38 12 8 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_12_2 : PLift (cut 38 12 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_12_3 : PLift (cut 38 12 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_12_4 : PLift (cut 38 12 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_12_5 : PLift (rest 38 12 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_12 : Rows 38 12 13 := single (bind c_38_12_0.down (bind c_38_12_1.down (bind c_38_12_2.down (bind c_38_12_3.down (bind c_38_12_4.down c_38_12_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_19_0 : PLift (cut 38 19 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_19_1 : PLift (cut 38 19 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_19_2 : PLift (cut 38 19 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_19_3 : PLift (cut 38 19 34 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_19_4 : PLift (rest 38 19 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_19 : Rows 38 19 20 := single (bind c_38_19_0.down (bind c_38_19_1.down (bind c_38_19_2.down (bind c_38_19_3.down c_38_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_33_0 : PLift (cut 38 33 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_33_1 : PLift (cut 38 33 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_33_2 : PLift (cut 38 33 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_33_3 : PLift (cut 38 33 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_33_4 : PLift (rest 38 33 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_33 : Rows 38 33 34 := single (bind c_38_33_0.down (bind c_38_33_1.down (bind c_38_33_2.down (bind c_38_33_3.down c_38_33_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_43 : PLift (many 38 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_43 : Rows 38 43 44 := block c_38_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_45_0 : PLift (cut 38 45 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_45_1 : PLift (cut 38 45 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_45_2 : PLift (cut 38 45 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_45_3 : PLift (rest 38 45 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_45 : Rows 38 45 46 := single (bind c_38_45_0.down (bind c_38_45_1.down (bind c_38_45_2.down c_38_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_0 : PLift (cut 38 53 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_1 : PLift (cut 38 53 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_2 : PLift (cut 38 53 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_3 : PLift (cut 38 53 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_4 : PLift (cut 38 53 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_5 : PLift (cut 38 53 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_6 : PLift (cut 38 53 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_53_7 : PLift (rest 38 53 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_53 : Rows 38 53 54 := single (bind c_38_53_0.down (bind c_38_53_1.down (bind c_38_53_2.down (bind c_38_53_3.down (bind c_38_53_4.down (bind c_38_53_5.down (bind c_38_53_6.down c_38_53_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_78 : PLift (many 38 78 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_78 : Rows 38 78 79 := block c_38_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_86 : PLift (many 38 86 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_86 : Rows 38 86 88 := block c_38_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_97_0 : PLift (cut 38 97 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_97_1 : PLift (cut 38 97 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_97_2 : PLift (rest 38 97 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_97 : Rows 38 97 98 := single (bind c_38_97_0.down (bind c_38_97_1.down c_38_97_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_39 : PLift (many 39 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_39 : Rows 39 39 40 := block c_39_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_56_0 : PLift (cut 39 56 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_56_1 : PLift (rest 39 56 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_56 : Rows 39 56 57 := single (bind c_39_56_0.down c_39_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_73_0 : PLift (cut 39 73 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_73_1 : PLift (cut 39 73 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_73_2 : PLift (cut 39 73 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_73_3 : PLift (cut 39 73 20 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_73_4 : PLift (rest 39 73 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_73 : Rows 39 73 74 := single (bind c_39_73_0.down (bind c_39_73_1.down (bind c_39_73_2.down (bind c_39_73_3.down c_39_73_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_76_0 : PLift (cut 39 76 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_76_1 : PLift (rest 39 76 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_76 : Rows 39 76 77 := single (bind c_39_76_0.down c_39_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_79 : PLift (many 39 79 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_79 : Rows 39 79 81 := block c_39_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_92 : PLift (many 39 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_92 : Rows 39 92 93 := block c_39_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_96 : PLift (many 39 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_96 : Rows 39 96 97 := block c_39_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_98 : PLift (many 39 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_98 : Rows 39 98 99 := block c_39_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_21_0 : PLift (cut 40 21 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_21_1 : PLift (rest 40 21 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_21 : Rows 40 21 22 := single (bind c_40_21_0.down c_40_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_31_0 : PLift (cut 40 31 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_31_1 : PLift (cut 40 31 31 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_31_2 : PLift (rest 40 31 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_31 : Rows 40 31 32 := single (bind c_40_31_0.down (bind c_40_31_1.down c_40_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_42_0 : PLift (cut 40 42 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_42_1 : PLift (cut 40 42 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_42_2 : PLift (cut 40 42 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_42_3 : PLift (rest 40 42 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_42 : Rows 40 42 43 := single (bind c_40_42_0.down (bind c_40_42_1.down (bind c_40_42_2.down c_40_42_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_46_0 : PLift (cut 40 46 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_46_1 : PLift (rest 40 46 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_46 : Rows 40 46 47 := single (bind c_40_46_0.down c_40_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_83_0 : PLift (cut 40 83 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_83_1 : PLift (cut 40 83 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_83_2 : PLift (cut 40 83 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_83_3 : PLift (rest 40 83 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_83 : Rows 40 83 84 := single (bind c_40_83_0.down (bind c_40_83_1.down (bind c_40_83_2.down c_40_83_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_92 : PLift (many 40 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_92 : Rows 40 92 93 := block c_40_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_106 : PLift (many 40 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_106 : Rows 40 106 107 := block c_40_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_25_0 : PLift (cut 41 25 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_25_1 : PLift (cut 41 25 6 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_25_2 : PLift (cut 41 25 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_25_3 : PLift (cut 41 25 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_25_4 : PLift (cut 41 25 31 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_25_5 : PLift (rest 41 25 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_25 : Rows 41 25 26 := single (bind c_41_25_0.down (bind c_41_25_1.down (bind c_41_25_2.down (bind c_41_25_3.down (bind c_41_25_4.down c_41_25_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_27_0 : PLift (cut 41 27 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_27_1 : PLift (cut 41 27 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_27_2 : PLift (cut 41 27 35 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_27_3 : PLift (rest 41 27 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_27 : Rows 41 27 28 := single (bind c_41_27_0.down (bind c_41_27_1.down (bind c_41_27_2.down c_41_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_40_0 : PLift (cut 41 40 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_40_1 : PLift (cut 41 40 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_40_2 : PLift (cut 41 40 22 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_40_3 : PLift (cut 41 40 37 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_40_4 : PLift (rest 41 40 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_40 : Rows 41 40 41 := single (bind c_41_40_0.down (bind c_41_40_1.down (bind c_41_40_2.down (bind c_41_40_3.down c_41_40_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_0 : PLift (cut 41 57 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_1 : PLift (cut 41 57 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_2 : PLift (cut 41 57 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_3 : PLift (cut 41 57 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_4 : PLift (cut 41 57 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_5 : PLift (cut 41 57 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_6 : PLift (cut 41 57 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_7 : PLift (cut 41 57 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_57_8 : PLift (rest 41 57 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_57 : Rows 41 57 58 := single (bind c_41_57_0.down (bind c_41_57_1.down (bind c_41_57_2.down (bind c_41_57_3.down (bind c_41_57_4.down (bind c_41_57_5.down (bind c_41_57_6.down (bind c_41_57_7.down c_41_57_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_2_0 : PLift (cut 42 2 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_2_1 : PLift (cut 42 2 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_2_2 : PLift (cut 42 2 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_2_3 : PLift (cut 42 2 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_2_4 : PLift (rest 42 2 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_2 : Rows 42 2 3 := single (bind c_42_2_0.down (bind c_42_2_1.down (bind c_42_2_2.down (bind c_42_2_3.down c_42_2_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_3_0 : PLift (cut 42 3 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_3_1 : PLift (cut 42 3 22 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_3_2 : PLift (rest 42 3 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_3 : Rows 42 3 4 := single (bind c_42_3_0.down (bind c_42_3_1.down c_42_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_5_0 : PLift (cut 42 5 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_5_1 : PLift (rest 42 5 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_5 : Rows 42 5 6 := single (bind c_42_5_0.down c_42_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_18 : PLift (many 42 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_18 : Rows 42 18 19 := block c_42_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_63_0 : PLift (cut 42 63 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_63_1 : PLift (cut 42 63 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_63_2 : PLift (cut 42 63 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_63_3 : PLift (rest 42 63 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_63 : Rows 42 63 64 := single (bind c_42_63_0.down (bind c_42_63_1.down (bind c_42_63_2.down c_42_63_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_71_0 : PLift (cut 42 71 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_71_1 : PLift (cut 42 71 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_71_2 : PLift (cut 42 71 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_71_3 : PLift (cut 42 71 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_71_4 : PLift (rest 42 71 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_71 : Rows 42 71 72 := single (bind c_42_71_0.down (bind c_42_71_1.down (bind c_42_71_2.down (bind c_42_71_3.down c_42_71_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_75 : PLift (many 42 75 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_75 : Rows 42 75 78 := block c_42_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_80_0 : PLift (cut 42 80 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_80_1 : PLift (rest 42 80 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_80 : Rows 42 80 81 := single (bind c_42_80_0.down c_42_80_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_100_0 : PLift (cut 42 100 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_100_1 : PLift (rest 42 100 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_100 : Rows 42 100 101 := single (bind c_42_100_0.down c_42_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_112 : PLift (many 42 112 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_112 : Rows 42 112 113 := block c_42_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_7_0 : PLift (cut 43 7 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_7_1 : PLift (rest 43 7 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_7 : Rows 43 7 8 := single (bind c_43_7_0.down c_43_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_22_0 : PLift (cut 43 22 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_22_1 : PLift (cut 43 22 22 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_22_2 : PLift (cut 43 22 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_22_3 : PLift (rest 43 22 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_22 : Rows 43 22 23 := single (bind c_43_22_0.down (bind c_43_22_1.down (bind c_43_22_2.down c_43_22_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_36_0 : PLift (cut 43 36 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_36_1 : PLift (rest 43 36 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_36 : Rows 43 36 37 := single (bind c_43_36_0.down c_43_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_37_0 : PLift (cut 43 37 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_37_1 : PLift (cut 43 37 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_37_2 : PLift (cut 43 37 22 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_37_3 : PLift (cut 43 37 38 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_37_4 : PLift (rest 43 37 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_37 : Rows 43 37 38 := single (bind c_43_37_0.down (bind c_43_37_1.down (bind c_43_37_2.down (bind c_43_37_3.down c_43_37_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_49_0 : PLift (cut 43 49 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_49_1 : PLift (cut 43 49 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_49_2 : PLift (rest 43 49 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_49 : Rows 43 49 50 := single (bind c_43_49_0.down (bind c_43_49_1.down c_43_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_50_0 : PLift (cut 43 50 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_50_1 : PLift (rest 43 50 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_50 : Rows 43 50 51 := single (bind c_43_50_0.down c_43_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_54_0 : PLift (cut 43 54 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_54_1 : PLift (rest 43 54 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_54 : Rows 43 54 55 := single (bind c_43_54_0.down c_43_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_55 : PLift (many 43 55 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_55 : Rows 43 55 57 := block c_43_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_103_0 : PLift (cut 43 103 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_103_1 : PLift (rest 43 103 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_103 : Rows 43 103 104 := single (bind c_43_103_0.down c_43_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_0_0 : PLift (cut 44 0 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_0_1 : PLift (cut 44 0 7 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_0_2 : PLift (rest 44 0 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_0 : Rows 44 0 1 := single (bind c_44_0_0.down (bind c_44_0_1.down c_44_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_0 : PLift (cut 44 12 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_1 : PLift (cut 44 12 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_2 : PLift (cut 44 12 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_3 : PLift (cut 44 12 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_4 : PLift (cut 44 12 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_5 : PLift (cut 44 12 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_6 : PLift (cut 44 12 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_12_7 : PLift (rest 44 12 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_12 : Rows 44 12 13 := single (bind c_44_12_0.down (bind c_44_12_1.down (bind c_44_12_2.down (bind c_44_12_3.down (bind c_44_12_4.down (bind c_44_12_5.down (bind c_44_12_6.down c_44_12_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_28_0 : PLift (cut 44 28 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_28_1 : PLift (cut 44 28 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_28_2 : PLift (cut 44 28 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_28_3 : PLift (cut 44 28 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_28_4 : PLift (cut 44 28 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_28_5 : PLift (cut 44 28 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_28_6 : PLift (rest 44 28 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_28 : Rows 44 28 29 := single (bind c_44_28_0.down (bind c_44_28_1.down (bind c_44_28_2.down (bind c_44_28_3.down (bind c_44_28_4.down (bind c_44_28_5.down c_44_28_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_33_0 : PLift (cut 44 33 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_33_1 : PLift (cut 44 33 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_33_2 : PLift (cut 44 33 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_33_3 : PLift (rest 44 33 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_33 : Rows 44 33 34 := single (bind c_44_33_0.down (bind c_44_33_1.down (bind c_44_33_2.down c_44_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_39 : PLift (many 44 39 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_39 : Rows 44 39 43 := block c_44_39.down

end KThree.SupportBatch3
