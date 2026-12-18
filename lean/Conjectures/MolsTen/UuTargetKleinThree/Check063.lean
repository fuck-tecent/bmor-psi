import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_0 : PLift (many 57 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_0 : Rows 57 0 1 := block c_57_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_1_0 : PLift (cut 57 1 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_1_1 : PLift (rest 57 1 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_1 : Rows 57 1 2 := single (bind c_57_1_0.down c_57_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_10_0 : PLift (cut 57 10 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_10_1 : PLift (rest 57 10 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_10 : Rows 57 10 11 := single (bind c_57_10_0.down c_57_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_25_0 : PLift (cut 57 25 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_25_1 : PLift (cut 57 25 35 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_25_2 : PLift (rest 57 25 51 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_25 : Rows 57 25 26 := single (bind c_57_25_0.down (bind c_57_25_1.down c_57_25_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_39_0 : PLift (cut 57 39 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_39_1 : PLift (rest 57 39 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_39 : Rows 57 39 40 := single (bind c_57_39_0.down c_57_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_75 : PLift (many 57 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_75 : Rows 57 75 76 := block c_57_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_81 : PLift (many 57 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_81 : Rows 57 81 82 := block c_57_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_110 : PLift (many 57 110 42 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_110 : Rows 57 110 152 := block c_57_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_11 : PLift (many 58 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_11 : Rows 58 11 12 := block c_58_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_15_0 : PLift (cut 58 15 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_15_1 : PLift (cut 58 15 27 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_15_2 : PLift (rest 58 15 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_15 : Rows 58 15 16 := single (bind c_58_15_0.down (bind c_58_15_1.down c_58_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_0 : PLift (cut 58 23 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_1 : PLift (cut 58 23 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_2 : PLift (cut 58 23 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_3 : PLift (cut 58 23 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_4 : PLift (cut 58 23 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_5 : PLift (cut 58 23 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_6 : PLift (cut 58 23 43 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_23_7 : PLift (rest 58 23 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_23 : Rows 58 23 24 := single (bind c_58_23_0.down (bind c_58_23_1.down (bind c_58_23_2.down (bind c_58_23_3.down (bind c_58_23_4.down (bind c_58_23_5.down (bind c_58_23_6.down c_58_23_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_26_0 : PLift (cut 58 26 0 42 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_26_1 : PLift (rest 58 26 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_26 : Rows 58 26 27 := single (bind c_58_26_0.down c_58_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_30_0 : PLift (cut 58 30 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_30_1 : PLift (cut 58 30 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_30_2 : PLift (rest 58 30 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_30 : Rows 58 30 31 := single (bind c_58_30_0.down (bind c_58_30_1.down c_58_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_59_0 : PLift (cut 58 59 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_59_1 : PLift (cut 58 59 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_59_2 : PLift (cut 58 59 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_59_3 : PLift (cut 58 59 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_59_4 : PLift (cut 58 59 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_59_5 : PLift (cut 58 59 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_59_6 : PLift (rest 58 59 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_59 : Rows 58 59 60 := single (bind c_58_59_0.down (bind c_58_59_1.down (bind c_58_59_2.down (bind c_58_59_3.down (bind c_58_59_4.down (bind c_58_59_5.down c_58_59_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_66_0 : PLift (cut 58 66 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_66_1 : PLift (cut 58 66 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_66_2 : PLift (cut 58 66 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_66_3 : PLift (cut 58 66 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_66_4 : PLift (cut 58 66 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_66_5 : PLift (rest 58 66 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_66 : Rows 58 66 67 := single (bind c_58_66_0.down (bind c_58_66_1.down (bind c_58_66_2.down (bind c_58_66_3.down (bind c_58_66_4.down c_58_66_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_77 : PLift (many 58 77 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_77 : Rows 58 77 79 := block c_58_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_83 : PLift (many 58 83 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_83 : Rows 58 83 86 := block c_58_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_87_0 : PLift (cut 58 87 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_87_1 : PLift (rest 58 87 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_87 : Rows 58 87 88 := single (bind c_58_87_0.down c_58_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_114_0 : PLift (cut 58 114 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_114_1 : PLift (rest 58 114 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_114 : Rows 58 114 115 := single (bind c_58_114_0.down c_58_114_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_2_0 : PLift (cut 59 2 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_2_1 : PLift (rest 59 2 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_2 : Rows 59 2 3 := single (bind c_59_2_0.down c_59_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_13_0 : PLift (cut 59 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_13_1 : PLift (cut 59 13 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_13_2 : PLift (cut 59 13 20 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_13_3 : PLift (cut 59 13 32 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_13_4 : PLift (rest 59 13 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_13 : Rows 59 13 14 := single (bind c_59_13_0.down (bind c_59_13_1.down (bind c_59_13_2.down (bind c_59_13_3.down c_59_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_40_0 : PLift (cut 59 40 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_40_1 : PLift (cut 59 40 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_40_2 : PLift (rest 59 40 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_40 : Rows 59 40 41 := single (bind c_59_40_0.down (bind c_59_40_1.down c_59_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_49 : PLift (many 59 49 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_49 : Rows 59 49 51 := block c_59_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_34_0 : PLift (cut 60 34 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_34_1 : PLift (cut 60 34 9 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_34_2 : PLift (rest 60 34 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_34 : Rows 60 34 35 := single (bind c_60_34_0.down (bind c_60_34_1.down c_60_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_38 : PLift (many 60 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_38 : Rows 60 38 39 := block c_60_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_0 : PLift (cut 60 48 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_1 : PLift (cut 60 48 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_2 : PLift (cut 60 48 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_3 : PLift (cut 60 48 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_4 : PLift (cut 60 48 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_5 : PLift (cut 60 48 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_6 : PLift (cut 60 48 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_48_7 : PLift (rest 60 48 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_48 : Rows 60 48 49 := single (bind c_60_48_0.down (bind c_60_48_1.down (bind c_60_48_2.down (bind c_60_48_3.down (bind c_60_48_4.down (bind c_60_48_5.down (bind c_60_48_6.down c_60_48_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_53_0 : PLift (cut 60 53 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_53_1 : PLift (rest 60 53 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_53 : Rows 60 53 54 := single (bind c_60_53_0.down c_60_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_68_0 : PLift (cut 60 68 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_68_1 : PLift (cut 60 68 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_68_2 : PLift (cut 60 68 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_68_3 : PLift (cut 60 68 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_68_4 : PLift (rest 60 68 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_68 : Rows 60 68 69 := single (bind c_60_68_0.down (bind c_60_68_1.down (bind c_60_68_2.down (bind c_60_68_3.down c_60_68_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_75 : PLift (many 60 75 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_75 : Rows 60 75 79 := block c_60_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_83 : PLift (many 60 83 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_83 : Rows 60 83 84 := block c_60_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_103 : PLift (many 60 103 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_103 : Rows 60 103 104 := block c_60_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_104_0 : PLift (cut 60 104 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_104_1 : PLift (cut 60 104 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_104_2 : PLift (rest 60 104 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_104 : Rows 60 104 105 := single (bind c_60_104_0.down (bind c_60_104_1.down c_60_104_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_9_0 : PLift (cut 61 9 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_9_1 : PLift (cut 61 9 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_9_2 : PLift (rest 61 9 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_9 : Rows 61 9 10 := single (bind c_61_9_0.down (bind c_61_9_1.down c_61_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_28_0 : PLift (cut 61 28 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_28_1 : PLift (cut 61 28 18 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_28_2 : PLift (cut 61 28 32 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_28_3 : PLift (cut 61 28 41 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_28_4 : PLift (rest 61 28 55 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_28 : Rows 61 28 29 := single (bind c_61_28_0.down (bind c_61_28_1.down (bind c_61_28_2.down (bind c_61_28_3.down c_61_28_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_31_0 : PLift (cut 61 31 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_31_1 : PLift (cut 61 31 27 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_31_2 : PLift (cut 61 31 41 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_31_3 : PLift (rest 61 31 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_31 : Rows 61 31 32 := single (bind c_61_31_0.down (bind c_61_31_1.down (bind c_61_31_2.down c_61_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_37 : PLift (many 61 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_37 : Rows 61 37 38 := block c_61_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_40_0 : PLift (cut 61 40 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_40_1 : PLift (cut 61 40 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_40_2 : PLift (rest 61 40 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_40 : Rows 61 40 41 := single (bind c_61_40_0.down (bind c_61_40_1.down c_61_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_50_0 : PLift (cut 61 50 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_50_1 : PLift (cut 61 50 13 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_50_2 : PLift (rest 61 50 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_50 : Rows 61 50 51 := single (bind c_61_50_0.down (bind c_61_50_1.down c_61_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_61_0 : PLift (cut 61 61 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_61_1 : PLift (cut 61 61 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_61_2 : PLift (cut 61 61 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_61_3 : PLift (cut 61 61 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_61_4 : PLift (cut 61 61 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_61_5 : PLift (rest 61 61 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_61 : Rows 61 61 62 := single (bind c_61_61_0.down (bind c_61_61_1.down (bind c_61_61_2.down (bind c_61_61_3.down (bind c_61_61_4.down c_61_61_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_98 : PLift (many 61 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_98 : Rows 61 98 99 := block c_61_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_101_0 : PLift (cut 61 101 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_101_1 : PLift (rest 61 101 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_101 : Rows 61 101 102 := single (bind c_61_101_0.down c_61_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_103_0 : PLift (cut 61 103 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_103_1 : PLift (cut 61 103 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_103_2 : PLift (cut 61 103 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_103_3 : PLift (rest 61 103 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_103 : Rows 61 103 104 := single (bind c_61_103_0.down (bind c_61_103_1.down (bind c_61_103_2.down c_61_103_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_6_0 : PLift (cut 62 6 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_6_1 : PLift (cut 62 6 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_6_2 : PLift (rest 62 6 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_6 : Rows 62 6 7 := single (bind c_62_6_0.down (bind c_62_6_1.down c_62_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_25_0 : PLift (cut 62 25 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_25_1 : PLift (rest 62 25 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_25 : Rows 62 25 26 := single (bind c_62_25_0.down c_62_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_32_0 : PLift (cut 62 32 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_32_1 : PLift (cut 62 32 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_32_2 : PLift (cut 62 32 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_32_3 : PLift (cut 62 32 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_32_4 : PLift (rest 62 32 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_32 : Rows 62 32 33 := single (bind c_62_32_0.down (bind c_62_32_1.down (bind c_62_32_2.down (bind c_62_32_3.down c_62_32_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_60_0 : PLift (cut 62 60 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_60_1 : PLift (cut 62 60 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_60_2 : PLift (cut 62 60 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_60_3 : PLift (rest 62 60 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_60 : Rows 62 60 61 := single (bind c_62_60_0.down (bind c_62_60_1.down (bind c_62_60_2.down c_62_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_13_0 : PLift (cut 63 13 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_13_1 : PLift (rest 63 13 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_13 : Rows 63 13 14 := single (bind c_63_13_0.down c_63_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_36_0 : PLift (cut 63 36 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_36_1 : PLift (rest 63 36 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_36 : Rows 63 36 37 := single (bind c_63_36_0.down c_63_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_39 : PLift (many 63 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_39 : Rows 63 39 40 := block c_63_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_66_0 : PLift (cut 63 66 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_66_1 : PLift (cut 63 66 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_66_2 : PLift (rest 63 66 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_66 : Rows 63 66 67 := single (bind c_63_66_0.down (bind c_63_66_1.down c_63_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_68_0 : PLift (cut 63 68 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_68_1 : PLift (rest 63 68 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_68 : Rows 63 68 69 := single (bind c_63_68_0.down c_63_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_18_0 : PLift (cut 64 18 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_18_1 : PLift (cut 64 18 20 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_18_2 : PLift (cut 64 18 34 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_18_3 : PLift (rest 64 18 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_18 : Rows 64 18 19 := single (bind c_64_18_0.down (bind c_64_18_1.down (bind c_64_18_2.down c_64_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_22_0 : PLift (cut 64 22 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_22_1 : PLift (cut 64 22 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_22_2 : PLift (cut 64 22 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_22_3 : PLift (cut 64 22 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_22_4 : PLift (rest 64 22 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_22 : Rows 64 22 23 := single (bind c_64_22_0.down (bind c_64_22_1.down (bind c_64_22_2.down (bind c_64_22_3.down c_64_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_40_0 : PLift (cut 64 40 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_40_1 : PLift (rest 64 40 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_40 : Rows 64 40 41 := single (bind c_64_40_0.down c_64_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_52_0 : PLift (cut 64 52 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_52_1 : PLift (cut 64 52 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_52_2 : PLift (cut 64 52 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_52_3 : PLift (cut 64 52 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_52_4 : PLift (rest 64 52 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_52 : Rows 64 52 53 := single (bind c_64_52_0.down (bind c_64_52_1.down (bind c_64_52_2.down (bind c_64_52_3.down c_64_52_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_61_0 : PLift (cut 64 61 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_61_1 : PLift (cut 64 61 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_61_2 : PLift (cut 64 61 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_61_3 : PLift (rest 64 61 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_61 : Rows 64 61 62 := single (bind c_64_61_0.down (bind c_64_61_1.down (bind c_64_61_2.down c_64_61_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_81_0 : PLift (cut 64 81 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_81_1 : PLift (cut 64 81 3 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_81_2 : PLift (rest 64 81 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_81 : Rows 64 81 82 := single (bind c_64_81_0.down (bind c_64_81_1.down c_64_81_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_83 : PLift (many 64 83 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_83 : Rows 64 83 85 := block c_64_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_97 : PLift (many 64 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_97 : Rows 64 97 98 := block c_64_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_101_0 : PLift (cut 64 101 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_101_1 : PLift (rest 64 101 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_101 : Rows 64 101 102 := single (bind c_64_101_0.down c_64_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_103_0 : PLift (cut 64 103 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_103_1 : PLift (rest 64 103 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_103 : Rows 64 103 104 := single (bind c_64_103_0.down c_64_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_0 : PLift (many 65 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_0 : Rows 65 0 1 := block c_65_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_11_0 : PLift (cut 65 11 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_11_1 : PLift (rest 65 11 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_11 : Rows 65 11 12 := single (bind c_65_11_0.down c_65_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_18_0 : PLift (cut 65 18 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_18_1 : PLift (cut 65 18 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_18_2 : PLift (cut 65 18 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_18_3 : PLift (rest 65 18 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_18 : Rows 65 18 19 := single (bind c_65_18_0.down (bind c_65_18_1.down (bind c_65_18_2.down c_65_18_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_29_0 : PLift (cut 65 29 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_29_1 : PLift (cut 65 29 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_29_2 : PLift (cut 65 29 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_29_3 : PLift (cut 65 29 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_29_4 : PLift (rest 65 29 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_29 : Rows 65 29 30 := single (bind c_65_29_0.down (bind c_65_29_1.down (bind c_65_29_2.down (bind c_65_29_3.down c_65_29_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_37_0 : PLift (cut 65 37 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_37_1 : PLift (rest 65 37 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_37 : Rows 65 37 38 := single (bind c_65_37_0.down c_65_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_49_0 : PLift (cut 65 49 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_49_1 : PLift (cut 65 49 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_49_2 : PLift (cut 65 49 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_49_3 : PLift (rest 65 49 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_49 : Rows 65 49 50 := single (bind c_65_49_0.down (bind c_65_49_1.down (bind c_65_49_2.down c_65_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_56_0 : PLift (cut 65 56 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_56_1 : PLift (rest 65 56 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_56 : Rows 65 56 57 := single (bind c_65_56_0.down c_65_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_57_0 : PLift (cut 65 57 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_57_1 : PLift (cut 65 57 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_57_2 : PLift (rest 65 57 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_57 : Rows 65 57 58 := single (bind c_65_57_0.down (bind c_65_57_1.down c_65_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_60_0 : PLift (cut 65 60 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_60_1 : PLift (rest 65 60 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_60 : Rows 65 60 61 := single (bind c_65_60_0.down c_65_60_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_76_0 : PLift (cut 65 76 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_76_1 : PLift (rest 65 76 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_76 : Rows 65 76 77 := single (bind c_65_76_0.down c_65_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_77 : PLift (many 65 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_77 : Rows 65 77 78 := block c_65_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_101_0 : PLift (cut 65 101 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_101_1 : PLift (rest 65 101 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_101 : Rows 65 101 102 := single (bind c_65_101_0.down c_65_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_4_0 : PLift (cut 66 4 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_4_1 : PLift (rest 66 4 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_4 : Rows 66 4 5 := single (bind c_66_4_0.down c_66_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_31_0 : PLift (cut 66 31 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_31_1 : PLift (cut 66 31 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_31_2 : PLift (cut 66 31 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_31_3 : PLift (cut 66 31 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_31_4 : PLift (cut 66 31 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_31_5 : PLift (cut 66 31 42 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_31_6 : PLift (rest 66 31 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_31 : Rows 66 31 32 := single (bind c_66_31_0.down (bind c_66_31_1.down (bind c_66_31_2.down (bind c_66_31_3.down (bind c_66_31_4.down (bind c_66_31_5.down c_66_31_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_35_0 : PLift (cut 66 35 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_35_1 : PLift (cut 66 35 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_35_2 : PLift (cut 66 35 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_35_3 : PLift (rest 66 35 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_35 : Rows 66 35 36 := single (bind c_66_35_0.down (bind c_66_35_1.down (bind c_66_35_2.down c_66_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_66_0 : PLift (cut 66 66 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_66_1 : PLift (cut 66 66 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_66_2 : PLift (rest 66 66 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_66 : Rows 66 66 67 := single (bind c_66_66_0.down (bind c_66_66_1.down c_66_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_77 : PLift (many 66 77 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_77 : Rows 66 77 80 := block c_66_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_87 : PLift (many 66 87 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_87 : Rows 66 87 88 := block c_66_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_17_0 : PLift (cut 67 17 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_17_1 : PLift (cut 67 17 23 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_17_2 : PLift (rest 67 17 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_17 : Rows 67 17 18 := single (bind c_67_17_0.down (bind c_67_17_1.down c_67_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_24_0 : PLift (cut 67 24 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_24_1 : PLift (rest 67 24 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_24 : Rows 67 24 25 := single (bind c_67_24_0.down c_67_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_0 : PLift (cut 67 72 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_1 : PLift (cut 67 72 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_2 : PLift (cut 67 72 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_3 : PLift (cut 67 72 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_4 : PLift (cut 67 72 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_5 : PLift (cut 67 72 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_6 : PLift (cut 67 72 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_72_7 : PLift (rest 67 72 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_72 : Rows 67 72 73 := single (bind c_67_72_0.down (bind c_67_72_1.down (bind c_67_72_2.down (bind c_67_72_3.down (bind c_67_72_4.down (bind c_67_72_5.down (bind c_67_72_6.down c_67_72_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_112_0 : PLift (cut 67 112 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_112_1 : PLift (cut 67 112 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_112_2 : PLift (cut 67 112 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_112_3 : PLift (rest 67 112 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_112 : Rows 67 112 113 := single (bind c_67_112_0.down (bind c_67_112_1.down (bind c_67_112_2.down c_67_112_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_5 : PLift (many 68 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_5 : Rows 68 5 6 := block c_68_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_31_0 : PLift (cut 68 31 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_31_1 : PLift (cut 68 31 29 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_31_2 : PLift (cut 68 31 38 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_31_3 : PLift (rest 68 31 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_31 : Rows 68 31 32 := single (bind c_68_31_0.down (bind c_68_31_1.down (bind c_68_31_2.down c_68_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_37 : PLift (many 68 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_37 : Rows 68 37 38 := block c_68_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_94_0 : PLift (cut 68 94 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_94_1 : PLift (cut 68 94 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_94_2 : PLift (rest 68 94 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_94 : Rows 68 94 95 := single (bind c_68_94_0.down (bind c_68_94_1.down c_68_94_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_103_0 : PLift (cut 68 103 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_103_1 : PLift (rest 68 103 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_103 : Rows 68 103 104 := single (bind c_68_103_0.down c_68_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_110_0 : PLift (cut 68 110 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_110_1 : PLift (cut 68 110 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_110_2 : PLift (rest 68 110 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_110 : Rows 68 110 111 := single (bind c_68_110_0.down (bind c_68_110_1.down c_68_110_2.down))

end KThree.SupportBatch3
