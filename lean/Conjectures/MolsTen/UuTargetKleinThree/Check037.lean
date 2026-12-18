import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_34_0 : PLift (cut 34 34 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_34_1 : PLift (cut 34 34 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_34_2 : PLift (cut 34 34 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_34_3 : PLift (cut 34 34 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_34_4 : PLift (cut 34 34 28 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_34_5 : PLift (cut 34 34 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_34_6 : PLift (rest 34 34 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_34 : Rows 34 34 35 := single (bind c_34_34_0.down (bind c_34_34_1.down (bind c_34_34_2.down (bind c_34_34_3.down (bind c_34_34_4.down (bind c_34_34_5.down c_34_34_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_51_0 : PLift (cut 34 51 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_51_1 : PLift (cut 34 51 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_51_2 : PLift (rest 34 51 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_51 : Rows 34 51 52 := single (bind c_34_51_0.down (bind c_34_51_1.down c_34_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_55 : PLift (many 34 55 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_55 : Rows 34 55 56 := block c_34_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_60_0 : PLift (cut 34 60 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_60_1 : PLift (rest 34 60 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_60 : Rows 34 60 61 := single (bind c_34_60_0.down c_34_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_61_0 : PLift (cut 34 61 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_61_1 : PLift (cut 34 61 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_61_2 : PLift (rest 34 61 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_61 : Rows 34 61 62 := single (bind c_34_61_0.down (bind c_34_61_1.down c_34_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_64_0 : PLift (cut 34 64 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_64_1 : PLift (rest 34 64 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_64 : Rows 34 64 65 := single (bind c_34_64_0.down c_34_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_75_0 : PLift (cut 34 75 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_75_1 : PLift (cut 34 75 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_75_2 : PLift (cut 34 75 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_75_3 : PLift (cut 34 75 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_75_4 : PLift (rest 34 75 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_75 : Rows 34 75 76 := single (bind c_34_75_0.down (bind c_34_75_1.down (bind c_34_75_2.down (bind c_34_75_3.down c_34_75_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_81 : PLift (many 34 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_81 : Rows 34 81 82 := block c_34_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_87 : PLift (many 34 87 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_87 : Rows 34 87 88 := block c_34_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_1 : PLift (many 35 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_1 : Rows 35 1 2 := block c_35_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_18_0 : PLift (cut 35 18 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_18_1 : PLift (cut 35 18 11 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_18_2 : PLift (rest 35 18 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_18 : Rows 35 18 19 := single (bind c_35_18_0.down (bind c_35_18_1.down c_35_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_26_0 : PLift (cut 35 26 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_26_1 : PLift (cut 35 26 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_26_2 : PLift (cut 35 26 22 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_26_3 : PLift (cut 35 26 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_26_4 : PLift (cut 35 26 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_26_5 : PLift (rest 35 26 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_26 : Rows 35 26 27 := single (bind c_35_26_0.down (bind c_35_26_1.down (bind c_35_26_2.down (bind c_35_26_3.down (bind c_35_26_4.down c_35_26_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_28_0 : PLift (cut 35 28 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_28_1 : PLift (cut 35 28 20 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_28_2 : PLift (cut 35 28 33 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_28_3 : PLift (rest 35 28 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_28 : Rows 35 28 29 := single (bind c_35_28_0.down (bind c_35_28_1.down (bind c_35_28_2.down c_35_28_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_44 : PLift (many 35 44 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_44 : Rows 35 44 46 := block c_35_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_54 : PLift (many 35 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_54 : Rows 35 54 55 := block c_35_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_56_0 : PLift (cut 35 56 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_56_1 : PLift (cut 35 56 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_56_2 : PLift (rest 35 56 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_56 : Rows 35 56 57 := single (bind c_35_56_0.down (bind c_35_56_1.down c_35_56_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_0 : PLift (cut 35 62 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_1 : PLift (cut 35 62 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_2 : PLift (cut 35 62 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_3 : PLift (cut 35 62 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_4 : PLift (cut 35 62 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_5 : PLift (cut 35 62 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_6 : PLift (cut 35 62 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_62_7 : PLift (rest 35 62 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_62 : Rows 35 62 63 := single (bind c_35_62_0.down (bind c_35_62_1.down (bind c_35_62_2.down (bind c_35_62_3.down (bind c_35_62_4.down (bind c_35_62_5.down (bind c_35_62_6.down c_35_62_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_75 : PLift (many 35 75 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_75 : Rows 35 75 78 := block c_35_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_80 : PLift (many 35 80 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_80 : Rows 35 80 81 := block c_35_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_9 : PLift (many 36 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_9 : Rows 36 9 10 := block c_36_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_14_0 : PLift (cut 36 14 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_14_1 : PLift (rest 36 14 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_14 : Rows 36 14 15 := single (bind c_36_14_0.down c_36_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_18_0 : PLift (cut 36 18 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_18_1 : PLift (rest 36 18 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_18 : Rows 36 18 19 := single (bind c_36_18_0.down c_36_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_28_0 : PLift (cut 36 28 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_28_1 : PLift (cut 36 28 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_28_2 : PLift (cut 36 28 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_28_3 : PLift (cut 36 28 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_28_4 : PLift (cut 36 28 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_28_5 : PLift (rest 36 28 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_28 : Rows 36 28 29 := single (bind c_36_28_0.down (bind c_36_28_1.down (bind c_36_28_2.down (bind c_36_28_3.down (bind c_36_28_4.down c_36_28_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_34_0 : PLift (cut 36 34 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_34_1 : PLift (cut 36 34 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_34_2 : PLift (cut 36 34 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_34_3 : PLift (cut 36 34 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_34_4 : PLift (rest 36 34 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_34 : Rows 36 34 35 := single (bind c_36_34_0.down (bind c_36_34_1.down (bind c_36_34_2.down (bind c_36_34_3.down c_36_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_49_0 : PLift (cut 36 49 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_49_1 : PLift (rest 36 49 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_49 : Rows 36 49 50 := single (bind c_36_49_0.down c_36_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_52_0 : PLift (cut 36 52 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_52_1 : PLift (rest 36 52 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_52 : Rows 36 52 53 := single (bind c_36_52_0.down c_36_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_57_0 : PLift (cut 36 57 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_57_1 : PLift (cut 36 57 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_57_2 : PLift (cut 36 57 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_57_3 : PLift (rest 36 57 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_57 : Rows 36 57 58 := single (bind c_36_57_0.down (bind c_36_57_1.down (bind c_36_57_2.down c_36_57_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_65_0 : PLift (cut 36 65 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_65_1 : PLift (rest 36 65 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_65 : Rows 36 65 66 := single (bind c_36_65_0.down c_36_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_66_0 : PLift (cut 36 66 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_66_1 : PLift (cut 36 66 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_66_2 : PLift (rest 36 66 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_66 : Rows 36 66 67 := single (bind c_36_66_0.down (bind c_36_66_1.down c_36_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_83 : PLift (many 36 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_83 : Rows 36 83 84 := block c_36_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_96 : PLift (many 36 96 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_96 : Rows 36 96 98 := block c_36_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_14_0 : PLift (cut 37 14 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_14_1 : PLift (cut 37 14 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_14_2 : PLift (cut 37 14 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_14_3 : PLift (cut 37 14 25 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_14_4 : PLift (cut 37 14 41 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_14_5 : PLift (rest 37 14 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_14 : Rows 37 14 15 := single (bind c_37_14_0.down (bind c_37_14_1.down (bind c_37_14_2.down (bind c_37_14_3.down (bind c_37_14_4.down c_37_14_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_18_0 : PLift (cut 37 18 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_18_1 : PLift (rest 37 18 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_18 : Rows 37 18 19 := single (bind c_37_18_0.down c_37_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_24_0 : PLift (cut 37 24 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_24_1 : PLift (cut 37 24 13 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_24_2 : PLift (cut 37 24 28 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_24_3 : PLift (cut 37 24 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_24_4 : PLift (cut 37 24 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_24_5 : PLift (cut 37 24 43 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_24_6 : PLift (rest 37 24 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_24 : Rows 37 24 25 := single (bind c_37_24_0.down (bind c_37_24_1.down (bind c_37_24_2.down (bind c_37_24_3.down (bind c_37_24_4.down (bind c_37_24_5.down c_37_24_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_35 : PLift (many 37 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_35 : Rows 37 35 36 := block c_37_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_0 : PLift (cut 37 48 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_1 : PLift (cut 37 48 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_2 : PLift (cut 37 48 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_3 : PLift (cut 37 48 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_4 : PLift (cut 37 48 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_5 : PLift (cut 37 48 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_6 : PLift (cut 37 48 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_7 : PLift (cut 37 48 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_48_8 : PLift (rest 37 48 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_48 : Rows 37 48 49 := single (bind c_37_48_0.down (bind c_37_48_1.down (bind c_37_48_2.down (bind c_37_48_3.down (bind c_37_48_4.down (bind c_37_48_5.down (bind c_37_48_6.down (bind c_37_48_7.down c_37_48_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_0 : PLift (cut 37 52 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_1 : PLift (cut 37 52 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_2 : PLift (cut 37 52 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_3 : PLift (cut 37 52 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_4 : PLift (cut 37 52 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_5 : PLift (cut 37 52 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_6 : PLift (cut 37 52 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_7 : PLift (cut 37 52 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_52_8 : PLift (rest 37 52 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_52 : Rows 37 52 53 := single (bind c_37_52_0.down (bind c_37_52_1.down (bind c_37_52_2.down (bind c_37_52_3.down (bind c_37_52_4.down (bind c_37_52_5.down (bind c_37_52_6.down (bind c_37_52_7.down c_37_52_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_82 : PLift (many 37 82 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_82 : Rows 37 82 83 := block c_37_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_106_0 : PLift (cut 37 106 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_106_1 : PLift (cut 37 106 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_106_2 : PLift (cut 37 106 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_106_3 : PLift (cut 37 106 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_106_4 : PLift (rest 37 106 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_106 : Rows 37 106 107 := single (bind c_37_106_0.down (bind c_37_106_1.down (bind c_37_106_2.down (bind c_37_106_3.down c_37_106_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_25_0 : PLift (cut 38 25 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_25_1 : PLift (cut 38 25 8 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_25_2 : PLift (rest 38 25 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_25 : Rows 38 25 26 := single (bind c_38_25_0.down (bind c_38_25_1.down c_38_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_0 : PLift (cut 38 28 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_1 : PLift (cut 38 28 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_2 : PLift (cut 38 28 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_3 : PLift (cut 38 28 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_4 : PLift (cut 38 28 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_5 : PLift (cut 38 28 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_6 : PLift (cut 38 28 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_7 : PLift (cut 38 28 32 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_8 : PLift (cut 38 28 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_28_9 : PLift (rest 38 28 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_28 : Rows 38 28 29 := single (bind c_38_28_0.down (bind c_38_28_1.down (bind c_38_28_2.down (bind c_38_28_3.down (bind c_38_28_4.down (bind c_38_28_5.down (bind c_38_28_6.down (bind c_38_28_7.down (bind c_38_28_8.down c_38_28_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_44 : PLift (many 38 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_44 : Rows 38 44 45 := block c_38_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_46_0 : PLift (cut 38 46 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_46_1 : PLift (cut 38 46 7 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_46_2 : PLift (rest 38 46 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_46 : Rows 38 46 47 := single (bind c_38_46_0.down (bind c_38_46_1.down c_38_46_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_65_0 : PLift (cut 38 65 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_65_1 : PLift (cut 38 65 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_65_2 : PLift (cut 38 65 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_65_3 : PLift (rest 38 65 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_65 : Rows 38 65 66 := single (bind c_38_65_0.down (bind c_38_65_1.down (bind c_38_65_2.down c_38_65_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_0 : PLift (cut 38 67 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_1 : PLift (cut 38 67 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_2 : PLift (cut 38 67 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_3 : PLift (cut 38 67 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_4 : PLift (cut 38 67 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_5 : PLift (cut 38 67 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_6 : PLift (cut 38 67 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_67_7 : PLift (rest 38 67 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_67 : Rows 38 67 68 := single (bind c_38_67_0.down (bind c_38_67_1.down (bind c_38_67_2.down (bind c_38_67_3.down (bind c_38_67_4.down (bind c_38_67_5.down (bind c_38_67_6.down c_38_67_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_98_0 : PLift (cut 38 98 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_98_1 : PLift (rest 38 98 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_98 : Rows 38 98 99 := single (bind c_38_98_0.down c_38_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_102_0 : PLift (cut 38 102 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_102_1 : PLift (cut 38 102 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_102_2 : PLift (rest 38 102 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_102 : Rows 38 102 103 := single (bind c_38_102_0.down (bind c_38_102_1.down c_38_102_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_9 : PLift (many 39 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_9 : Rows 39 9 10 := block c_39_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_11_0 : PLift (cut 39 11 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_11_1 : PLift (rest 39 11 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_11 : Rows 39 11 12 := single (bind c_39_11_0.down c_39_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_66_0 : PLift (cut 39 66 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_66_1 : PLift (rest 39 66 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_66 : Rows 39 66 67 := single (bind c_39_66_0.down c_39_66_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_71_0 : PLift (cut 39 71 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_71_1 : PLift (rest 39 71 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_71 : Rows 39 71 72 := single (bind c_39_71_0.down c_39_71_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_93_0 : PLift (cut 39 93 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_93_1 : PLift (rest 39 93 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_93 : Rows 39 93 94 := single (bind c_39_93_0.down c_39_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_94 : PLift (many 39 94 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_94 : Rows 39 94 96 := block c_39_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_109_0 : PLift (cut 39 109 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_109_1 : PLift (rest 39 109 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_109 : Rows 39 109 110 := single (bind c_39_109_0.down c_39_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_2_0 : PLift (cut 40 2 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_2_1 : PLift (cut 40 2 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_2_2 : PLift (cut 40 2 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_2_3 : PLift (cut 40 2 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_2_4 : PLift (rest 40 2 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_2 : Rows 40 2 3 := single (bind c_40_2_0.down (bind c_40_2_1.down (bind c_40_2_2.down (bind c_40_2_3.down c_40_2_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_39_0 : PLift (cut 40 39 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_39_1 : PLift (cut 40 39 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_39_2 : PLift (cut 40 39 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_39_3 : PLift (cut 40 39 37 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_39_4 : PLift (cut 40 39 43 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_39_5 : PLift (rest 40 39 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_39 : Rows 40 39 40 := single (bind c_40_39_0.down (bind c_40_39_1.down (bind c_40_39_2.down (bind c_40_39_3.down (bind c_40_39_4.down c_40_39_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_59_0 : PLift (cut 40 59 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_59_1 : PLift (cut 40 59 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_59_2 : PLift (cut 40 59 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_59_3 : PLift (rest 40 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_59 : Rows 40 59 60 := single (bind c_40_59_0.down (bind c_40_59_1.down (bind c_40_59_2.down c_40_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_84 : PLift (many 40 84 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_84 : Rows 40 84 87 := block c_40_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_89 : PLift (many 40 89 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_89 : Rows 40 89 92 := block c_40_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_13_0 : PLift (cut 41 13 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_13_1 : PLift (cut 41 13 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_13_2 : PLift (cut 41 13 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_13_3 : PLift (cut 41 13 26 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_13_4 : PLift (rest 41 13 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_13 : Rows 41 13 14 := single (bind c_41_13_0.down (bind c_41_13_1.down (bind c_41_13_2.down (bind c_41_13_3.down c_41_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_29_0 : PLift (cut 41 29 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_29_1 : PLift (cut 41 29 31 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_29_2 : PLift (rest 41 29 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_29 : Rows 41 29 30 := single (bind c_41_29_0.down (bind c_41_29_1.down c_41_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_36_0 : PLift (cut 41 36 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_36_1 : PLift (cut 41 36 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_36_2 : PLift (cut 41 36 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_36_3 : PLift (cut 41 36 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_36_4 : PLift (cut 41 36 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_36_5 : PLift (rest 41 36 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_36 : Rows 41 36 37 := single (bind c_41_36_0.down (bind c_41_36_1.down (bind c_41_36_2.down (bind c_41_36_3.down (bind c_41_36_4.down c_41_36_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_38_0 : PLift (cut 41 38 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_38_1 : PLift (cut 41 38 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_38_2 : PLift (cut 41 38 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_38_3 : PLift (cut 41 38 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_38_4 : PLift (rest 41 38 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_38 : Rows 41 38 39 := single (bind c_41_38_0.down (bind c_41_38_1.down (bind c_41_38_2.down (bind c_41_38_3.down c_41_38_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_43_0 : PLift (cut 41 43 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_43_1 : PLift (cut 41 43 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_43_2 : PLift (cut 41 43 7 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_43_3 : PLift (rest 41 43 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_43 : Rows 41 43 44 := single (bind c_41_43_0.down (bind c_41_43_1.down (bind c_41_43_2.down c_41_43_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_46 : PLift (many 41 46 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_46 : Rows 41 46 48 := block c_41_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_54_0 : PLift (cut 41 54 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_54_1 : PLift (rest 41 54 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_54 : Rows 41 54 55 := single (bind c_41_54_0.down c_41_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_22_0 : PLift (cut 42 22 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_22_1 : PLift (rest 42 22 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_22 : Rows 42 22 23 := single (bind c_42_22_0.down c_42_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_37_0 : PLift (cut 42 37 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_37_1 : PLift (cut 42 37 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_37_2 : PLift (rest 42 37 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_37 : Rows 42 37 38 := single (bind c_42_37_0.down (bind c_42_37_1.down c_42_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_60_0 : PLift (cut 42 60 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_60_1 : PLift (cut 42 60 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_60_2 : PLift (cut 42 60 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_60_3 : PLift (cut 42 60 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_60_4 : PLift (rest 42 60 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_60 : Rows 42 60 61 := single (bind c_42_60_0.down (bind c_42_60_1.down (bind c_42_60_2.down (bind c_42_60_3.down c_42_60_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_81 : PLift (many 42 81 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_81 : Rows 42 81 83 := block c_42_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_101_0 : PLift (cut 42 101 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_101_1 : PLift (rest 42 101 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_101 : Rows 42 101 102 := single (bind c_42_101_0.down c_42_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_107_0 : PLift (cut 42 107 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_107_1 : PLift (cut 42 107 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_107_2 : PLift (rest 42 107 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_107 : Rows 42 107 108 := single (bind c_42_107_0.down (bind c_42_107_1.down c_42_107_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_0_0 : PLift (cut 43 0 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_0_1 : PLift (rest 43 0 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_0 : Rows 43 0 1 := single (bind c_43_0_0.down c_43_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_16_0 : PLift (cut 43 16 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_16_1 : PLift (cut 43 16 14 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_16_2 : PLift (rest 43 16 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_16 : Rows 43 16 17 := single (bind c_43_16_0.down (bind c_43_16_1.down c_43_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_18_0 : PLift (cut 43 18 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_18_1 : PLift (cut 43 18 19 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_18_2 : PLift (rest 43 18 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_18 : Rows 43 18 19 := single (bind c_43_18_0.down (bind c_43_18_1.down c_43_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_41_0 : PLift (cut 43 41 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_41_1 : PLift (cut 43 41 24 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_41_2 : PLift (rest 43 41 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_41 : Rows 43 41 42 := single (bind c_43_41_0.down (bind c_43_41_1.down c_43_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_47_0 : PLift (cut 43 47 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_47_1 : PLift (cut 43 47 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_47_2 : PLift (rest 43 47 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_47 : Rows 43 47 48 := single (bind c_43_47_0.down (bind c_43_47_1.down c_43_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_59_0 : PLift (cut 43 59 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_59_1 : PLift (cut 43 59 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_59_2 : PLift (cut 43 59 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_59_3 : PLift (rest 43 59 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_59 : Rows 43 59 60 := single (bind c_43_59_0.down (bind c_43_59_1.down (bind c_43_59_2.down c_43_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_64_0 : PLift (cut 43 64 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_64_1 : PLift (cut 43 64 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_64_2 : PLift (cut 43 64 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_64_3 : PLift (cut 43 64 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_64_4 : PLift (cut 43 64 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_64_5 : PLift (cut 43 64 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_64_6 : PLift (rest 43 64 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_64 : Rows 43 64 65 := single (bind c_43_64_0.down (bind c_43_64_1.down (bind c_43_64_2.down (bind c_43_64_3.down (bind c_43_64_4.down (bind c_43_64_5.down c_43_64_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_66_0 : PLift (cut 43 66 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_66_1 : PLift (cut 43 66 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_66_2 : PLift (cut 43 66 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_66_3 : PLift (cut 43 66 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_66_4 : PLift (cut 43 66 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_66_5 : PLift (cut 43 66 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_66_6 : PLift (rest 43 66 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_66 : Rows 43 66 67 := single (bind c_43_66_0.down (bind c_43_66_1.down (bind c_43_66_2.down (bind c_43_66_3.down (bind c_43_66_4.down (bind c_43_66_5.down c_43_66_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_83 : PLift (many 43 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_83 : Rows 43 83 84 := block c_43_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_117_0 : PLift (cut 43 117 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_117_1 : PLift (rest 43 117 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_117 : Rows 43 117 118 := single (bind c_43_117_0.down c_43_117_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_3_0 : PLift (cut 44 3 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_3_1 : PLift (rest 44 3 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_3 : Rows 44 3 4 := single (bind c_44_3_0.down c_44_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_26_0 : PLift (cut 44 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_26_1 : PLift (cut 44 26 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_26_2 : PLift (rest 44 26 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_26 : Rows 44 26 27 := single (bind c_44_26_0.down (bind c_44_26_1.down c_44_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_35_0 : PLift (cut 44 35 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_35_1 : PLift (cut 44 35 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_35_2 : PLift (cut 44 35 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_35_3 : PLift (rest 44 35 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_35 : Rows 44 35 36 := single (bind c_44_35_0.down (bind c_44_35_1.down (bind c_44_35_2.down c_44_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_45 : PLift (many 44 45 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_45 : Rows 44 45 48 := block c_44_45.down

end KThree.SupportBatch3
