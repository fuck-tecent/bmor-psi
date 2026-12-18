import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_14 : PLift (many 57 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_14 : Rows 57 14 15 := block c_57_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_0 : PLift (cut 57 18 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_1 : PLift (cut 57 18 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_2 : PLift (cut 57 18 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_3 : PLift (cut 57 18 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_4 : PLift (cut 57 18 30 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_5 : PLift (cut 57 18 44 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_6 : PLift (cut 57 18 45 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_18_7 : PLift (rest 57 18 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_18 : Rows 57 18 19 := single (bind c_57_18_0.down (bind c_57_18_1.down (bind c_57_18_2.down (bind c_57_18_3.down (bind c_57_18_4.down (bind c_57_18_5.down (bind c_57_18_6.down c_57_18_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_24_0 : PLift (cut 57 24 0 44 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_24_1 : PLift (rest 57 24 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_24 : Rows 57 24 25 := single (bind c_57_24_0.down c_57_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_26_0 : PLift (cut 57 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_26_1 : PLift (cut 57 26 10 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_26_2 : PLift (cut 57 26 27 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_26_3 : PLift (rest 57 26 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_26 : Rows 57 26 27 := single (bind c_57_26_0.down (bind c_57_26_1.down (bind c_57_26_2.down c_57_26_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_57_0 : PLift (cut 57 57 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_57_1 : PLift (cut 57 57 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_57_2 : PLift (cut 57 57 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_57_3 : PLift (rest 57 57 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_57 : Rows 57 57 58 := single (bind c_57_57_0.down (bind c_57_57_1.down (bind c_57_57_2.down c_57_57_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_66_0 : PLift (cut 57 66 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_66_1 : PLift (rest 57 66 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_66 : Rows 57 66 67 := single (bind c_57_66_0.down c_57_66_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_68_0 : PLift (cut 57 68 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_68_1 : PLift (rest 57 68 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_68 : Rows 57 68 69 := single (bind c_57_68_0.down c_57_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_96 : PLift (many 57 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_96 : Rows 57 96 97 := block c_57_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_103_0 : PLift (cut 57 103 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_103_1 : PLift (rest 57 103 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_103 : Rows 57 103 104 := single (bind c_57_103_0.down c_57_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_108_0 : PLift (cut 57 108 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_108_1 : PLift (rest 57 108 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_108 : Rows 57 108 109 := single (bind c_57_108_0.down c_57_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_25_0 : PLift (cut 58 25 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_25_1 : PLift (cut 58 25 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_25_2 : PLift (cut 58 25 21 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_25_3 : PLift (cut 58 25 36 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_25_4 : PLift (rest 58 25 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_25 : Rows 58 25 26 := single (bind c_58_25_0.down (bind c_58_25_1.down (bind c_58_25_2.down (bind c_58_25_3.down c_58_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_27_0 : PLift (cut 58 27 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_27_1 : PLift (cut 58 27 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_27_2 : PLift (cut 58 27 22 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_27_3 : PLift (rest 58 27 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_27 : Rows 58 27 28 := single (bind c_58_27_0.down (bind c_58_27_1.down (bind c_58_27_2.down c_58_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_60_0 : PLift (cut 58 60 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_60_1 : PLift (cut 58 60 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_60_2 : PLift (rest 58 60 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_60 : Rows 58 60 61 := single (bind c_58_60_0.down (bind c_58_60_1.down c_58_60_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_61_0 : PLift (cut 58 61 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_61_1 : PLift (cut 58 61 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_61_2 : PLift (cut 58 61 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_61_3 : PLift (cut 58 61 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_61_4 : PLift (rest 58 61 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_61 : Rows 58 61 62 := single (bind c_58_61_0.down (bind c_58_61_1.down (bind c_58_61_2.down (bind c_58_61_3.down c_58_61_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_70_0 : PLift (cut 58 70 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_70_1 : PLift (cut 58 70 24 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_70_2 : PLift (rest 58 70 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_70 : Rows 58 70 71 := single (bind c_58_70_0.down (bind c_58_70_1.down c_58_70_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_72_0 : PLift (cut 58 72 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_72_1 : PLift (cut 58 72 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_72_2 : PLift (cut 58 72 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_72_3 : PLift (cut 58 72 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_72_4 : PLift (rest 58 72 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_72 : Rows 58 72 73 := single (bind c_58_72_0.down (bind c_58_72_1.down (bind c_58_72_2.down (bind c_58_72_3.down c_58_72_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_80 : PLift (many 58 80 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_80 : Rows 58 80 83 := block c_58_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_6 : PLift (many 59 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_6 : Rows 59 6 7 := block c_59_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_14_0 : PLift (cut 59 14 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_14_1 : PLift (cut 59 14 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_14_2 : PLift (cut 59 14 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_14_3 : PLift (cut 59 14 23 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_14_4 : PLift (rest 59 14 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_14 : Rows 59 14 15 := single (bind c_59_14_0.down (bind c_59_14_1.down (bind c_59_14_2.down (bind c_59_14_3.down c_59_14_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_18_0 : PLift (cut 59 18 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_18_1 : PLift (cut 59 18 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_18_2 : PLift (rest 59 18 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_18 : Rows 59 18 19 := single (bind c_59_18_0.down (bind c_59_18_1.down c_59_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_19_0 : PLift (cut 59 19 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_19_1 : PLift (cut 59 19 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_19_2 : PLift (cut 59 19 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_19_3 : PLift (cut 59 19 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_19_4 : PLift (cut 59 19 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_19_5 : PLift (cut 59 19 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_19_6 : PLift (rest 59 19 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_19 : Rows 59 19 20 := single (bind c_59_19_0.down (bind c_59_19_1.down (bind c_59_19_2.down (bind c_59_19_3.down (bind c_59_19_4.down (bind c_59_19_5.down c_59_19_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_27 : PLift (many 59 27 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_27 : Rows 59 27 30 := block c_59_27.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_45 : PLift (many 59 45 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_45 : Rows 59 45 47 := block c_59_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_52_0 : PLift (cut 59 52 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_52_1 : PLift (cut 59 52 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_52_2 : PLift (rest 59 52 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_52 : Rows 59 52 53 := single (bind c_59_52_0.down (bind c_59_52_1.down c_59_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_60 : PLift (many 59 60 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_60 : Rows 59 60 64 := block c_59_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_68 : PLift (many 59 68 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_68 : Rows 59 68 69 := block c_59_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_71 : PLift (many 59 71 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_71 : Rows 59 71 74 := block c_59_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_0 : PLift (many 60 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_0 : Rows 60 0 1 := block c_60_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_5_0 : PLift (cut 60 5 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_5_1 : PLift (rest 60 5 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_5 : Rows 60 5 6 := single (bind c_60_5_0.down c_60_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_11 : PLift (many 60 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_11 : Rows 60 11 12 := block c_60_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_18_0 : PLift (cut 60 18 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_18_1 : PLift (cut 60 18 33 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_18_2 : PLift (rest 60 18 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_18 : Rows 60 18 19 := single (bind c_60_18_0.down (bind c_60_18_1.down c_60_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_26_0 : PLift (cut 60 26 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_26_1 : PLift (cut 60 26 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_26_2 : PLift (cut 60 26 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_26_3 : PLift (cut 60 26 33 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_26_4 : PLift (rest 60 26 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_26 : Rows 60 26 27 := single (bind c_60_26_0.down (bind c_60_26_1.down (bind c_60_26_2.down (bind c_60_26_3.down c_60_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_46_0 : PLift (cut 60 46 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_46_1 : PLift (rest 60 46 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_46 : Rows 60 46 47 := single (bind c_60_46_0.down c_60_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_86_0 : PLift (cut 60 86 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_86_1 : PLift (cut 60 86 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_86_2 : PLift (rest 60 86 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_86 : Rows 60 86 87 := single (bind c_60_86_0.down (bind c_60_86_1.down c_60_86_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_90 : PLift (many 60 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_90 : Rows 60 90 92 := block c_60_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_94_0 : PLift (cut 60 94 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_94_1 : PLift (rest 60 94 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_94 : Rows 60 94 95 := single (bind c_60_94_0.down c_60_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_105 : PLift (many 60 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_105 : Rows 60 105 106 := block c_60_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_107_0 : PLift (cut 60 107 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_107_1 : PLift (rest 60 107 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_107 : Rows 60 107 108 := single (bind c_60_107_0.down c_60_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_114 : PLift (many 60 114 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_114 : Rows 60 114 150 := block c_60_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_12_0 : PLift (cut 61 12 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_12_1 : PLift (cut 61 12 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_12_2 : PLift (rest 61 12 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_12 : Rows 61 12 13 := single (bind c_61_12_0.down (bind c_61_12_1.down c_61_12_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_20_0 : PLift (cut 61 20 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_20_1 : PLift (cut 61 20 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_20_2 : PLift (cut 61 20 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_20_3 : PLift (cut 61 20 31 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_20_4 : PLift (rest 61 20 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_20 : Rows 61 20 21 := single (bind c_61_20_0.down (bind c_61_20_1.down (bind c_61_20_2.down (bind c_61_20_3.down c_61_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_29_0 : PLift (cut 61 29 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_29_1 : PLift (cut 61 29 13 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_29_2 : PLift (rest 61 29 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_29 : Rows 61 29 30 := single (bind c_61_29_0.down (bind c_61_29_1.down c_61_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_34_0 : PLift (cut 61 34 0 46 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_34_1 : PLift (rest 61 34 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_34 : Rows 61 34 35 := single (bind c_61_34_0.down c_61_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_64_0 : PLift (cut 61 64 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_64_1 : PLift (cut 61 64 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_64_2 : PLift (rest 61 64 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_64 : Rows 61 64 65 := single (bind c_61_64_0.down (bind c_61_64_1.down c_61_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_86_0 : PLift (cut 61 86 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_86_1 : PLift (rest 61 86 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_86 : Rows 61 86 87 := single (bind c_61_86_0.down c_61_86_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_111_0 : PLift (cut 61 111 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_111_1 : PLift (rest 61 111 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_111 : Rows 61 111 112 := single (bind c_61_111_0.down c_61_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_113_0 : PLift (cut 61 113 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_113_1 : PLift (rest 61 113 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_113 : Rows 61 113 114 := single (bind c_61_113_0.down c_61_113_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_115 : PLift (many 61 115 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_115 : Rows 61 115 116 := block c_61_115.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_2_0 : PLift (cut 62 2 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_2_1 : PLift (rest 62 2 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_2 : Rows 62 2 3 := single (bind c_62_2_0.down c_62_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_5_0 : PLift (cut 62 5 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_5_1 : PLift (cut 62 5 12 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_5_2 : PLift (cut 62 5 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_5_3 : PLift (rest 62 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_5 : Rows 62 5 6 := single (bind c_62_5_0.down (bind c_62_5_1.down (bind c_62_5_2.down c_62_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_17_0 : PLift (cut 62 17 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_17_1 : PLift (rest 62 17 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_17 : Rows 62 17 18 := single (bind c_62_17_0.down c_62_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_27 : PLift (many 62 27 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_27 : Rows 62 27 28 := block c_62_27.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_61 : PLift (many 62 61 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_61 : Rows 62 61 64 := block c_62_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_17_0 : PLift (cut 63 17 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_17_1 : PLift (rest 63 17 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_17 : Rows 63 17 18 := single (bind c_63_17_0.down c_63_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_59_0 : PLift (cut 63 59 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_59_1 : PLift (cut 63 59 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_59_2 : PLift (rest 63 59 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_59 : Rows 63 59 60 := single (bind c_63_59_0.down (bind c_63_59_1.down c_63_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_67_0 : PLift (cut 63 67 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_67_1 : PLift (cut 63 67 15 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_67_2 : PLift (cut 63 67 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_67_3 : PLift (rest 63 67 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_67 : Rows 63 67 68 := single (bind c_63_67_0.down (bind c_63_67_1.down (bind c_63_67_2.down c_63_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_79_0 : PLift (cut 63 79 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_79_1 : PLift (rest 63 79 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_79 : Rows 63 79 80 := single (bind c_63_79_0.down c_63_79_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_86 : PLift (many 63 86 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_86 : Rows 63 86 88 := block c_63_86.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_93_0 : PLift (cut 63 93 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_93_1 : PLift (rest 63 93 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_93 : Rows 63 93 94 := single (bind c_63_93_0.down c_63_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_0 : PLift (many 64 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_0 : Rows 64 0 1 := block c_64_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_10_0 : PLift (cut 64 10 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_10_1 : PLift (rest 64 10 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_10 : Rows 64 10 11 := single (bind c_64_10_0.down c_64_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_15_0 : PLift (cut 64 15 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_15_1 : PLift (cut 64 15 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_15_2 : PLift (cut 64 15 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_15_3 : PLift (cut 64 15 33 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_15_4 : PLift (cut 64 15 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_15_5 : PLift (rest 64 15 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_15 : Rows 64 15 16 := single (bind c_64_15_0.down (bind c_64_15_1.down (bind c_64_15_2.down (bind c_64_15_3.down (bind c_64_15_4.down c_64_15_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_19_0 : PLift (cut 64 19 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_19_1 : PLift (cut 64 19 20 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_19_2 : PLift (cut 64 19 37 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_19_3 : PLift (rest 64 19 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_19 : Rows 64 19 20 := single (bind c_64_19_0.down (bind c_64_19_1.down (bind c_64_19_2.down c_64_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_27_0 : PLift (cut 64 27 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_27_1 : PLift (cut 64 27 25 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_27_2 : PLift (rest 64 27 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_27 : Rows 64 27 28 := single (bind c_64_27_0.down (bind c_64_27_1.down c_64_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_0 : PLift (cut 64 30 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_1 : PLift (cut 64 30 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_2 : PLift (cut 64 30 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_3 : PLift (cut 64 30 28 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_4 : PLift (cut 64 30 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_5 : PLift (cut 64 30 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_6 : PLift (cut 64 30 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_30_7 : PLift (rest 64 30 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_30 : Rows 64 30 31 := single (bind c_64_30_0.down (bind c_64_30_1.down (bind c_64_30_2.down (bind c_64_30_3.down (bind c_64_30_4.down (bind c_64_30_5.down (bind c_64_30_6.down c_64_30_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_46 : PLift (many 64 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_46 : Rows 64 46 47 := block c_64_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_59_0 : PLift (cut 64 59 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_59_1 : PLift (cut 64 59 19 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_59_2 : PLift (rest 64 59 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_59 : Rows 64 59 60 := single (bind c_64_59_0.down (bind c_64_59_1.down c_64_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_76_0 : PLift (cut 64 76 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_76_1 : PLift (rest 64 76 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_76 : Rows 64 76 77 := single (bind c_64_76_0.down c_64_76_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_82_0 : PLift (cut 64 82 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_82_1 : PLift (cut 64 82 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_82_2 : PLift (rest 64 82 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_82 : Rows 64 82 83 := single (bind c_64_82_0.down (bind c_64_82_1.down c_64_82_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_113 : PLift (many 64 113 39 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_113 : Rows 64 113 152 := block c_64_113.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_23_0 : PLift (cut 65 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_23_1 : PLift (cut 65 23 8 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_23_2 : PLift (cut 65 23 19 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_23_3 : PLift (rest 65 23 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_23 : Rows 65 23 24 := single (bind c_65_23_0.down (bind c_65_23_1.down (bind c_65_23_2.down c_65_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_30_0 : PLift (cut 65 30 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_30_1 : PLift (rest 65 30 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_30 : Rows 65 30 31 := single (bind c_65_30_0.down c_65_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_0 : PLift (cut 65 36 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_1 : PLift (cut 65 36 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_2 : PLift (cut 65 36 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_3 : PLift (cut 65 36 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_4 : PLift (cut 65 36 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_5 : PLift (cut 65 36 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_6 : PLift (cut 65 36 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_7 : PLift (cut 65 36 33 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_8 : PLift (cut 65 36 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_9 : PLift (cut 65 36 44 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_36_10 : PLift (rest 65 36 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_36 : Rows 65 36 37 := single (bind c_65_36_0.down (bind c_65_36_1.down (bind c_65_36_2.down (bind c_65_36_3.down (bind c_65_36_4.down (bind c_65_36_5.down (bind c_65_36_6.down (bind c_65_36_7.down (bind c_65_36_8.down (bind c_65_36_9.down c_65_36_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_39 : PLift (many 65 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_39 : Rows 65 39 40 := block c_65_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_41 : PLift (many 65 41 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_41 : Rows 65 41 43 := block c_65_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_53_0 : PLift (cut 65 53 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_53_1 : PLift (rest 65 53 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_53 : Rows 65 53 54 := single (bind c_65_53_0.down c_65_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_62_0 : PLift (cut 65 62 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_62_1 : PLift (cut 65 62 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_62_2 : PLift (cut 65 62 22 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_62_3 : PLift (rest 65 62 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_62 : Rows 65 62 63 := single (bind c_65_62_0.down (bind c_65_62_1.down (bind c_65_62_2.down c_65_62_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_63 : PLift (many 65 63 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_63 : Rows 65 63 64 := block c_65_63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_92 : PLift (many 65 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_92 : Rows 65 92 93 := block c_65_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_41_0 : PLift (cut 66 41 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_41_1 : PLift (cut 66 41 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_41_2 : PLift (rest 66 41 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_41 : Rows 66 41 42 := single (bind c_66_41_0.down (bind c_66_41_1.down c_66_41_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_58_0 : PLift (cut 66 58 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_58_1 : PLift (cut 66 58 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_58_2 : PLift (cut 66 58 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_58_3 : PLift (rest 66 58 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_58 : Rows 66 58 59 := single (bind c_66_58_0.down (bind c_66_58_1.down (bind c_66_58_2.down c_66_58_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_75 : PLift (many 66 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_75 : Rows 66 75 76 := block c_66_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_89_0 : PLift (cut 66 89 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_89_1 : PLift (rest 66 89 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_89 : Rows 66 89 90 := single (bind c_66_89_0.down c_66_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_97_0 : PLift (cut 66 97 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_97_1 : PLift (rest 66 97 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_97 : Rows 66 97 98 := single (bind c_66_97_0.down c_66_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_103 : PLift (many 66 103 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_103 : Rows 66 103 105 := block c_66_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_19_0 : PLift (cut 67 19 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_19_1 : PLift (cut 67 19 24 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_19_2 : PLift (rest 67 19 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_19 : Rows 67 19 20 := single (bind c_67_19_0.down (bind c_67_19_1.down c_67_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_20 : PLift (many 67 20 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_20 : Rows 67 20 21 := block c_67_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_29 : PLift (many 67 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_29 : Rows 67 29 30 := block c_67_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_32 : PLift (many 67 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_32 : Rows 67 32 33 := block c_67_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_45_0 : PLift (cut 67 45 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_45_1 : PLift (cut 67 45 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_45_2 : PLift (cut 67 45 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_45_3 : PLift (cut 67 45 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_45_4 : PLift (cut 67 45 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_45_5 : PLift (rest 67 45 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_45 : Rows 67 45 46 := single (bind c_67_45_0.down (bind c_67_45_1.down (bind c_67_45_2.down (bind c_67_45_3.down (bind c_67_45_4.down c_67_45_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_53_0 : PLift (cut 67 53 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_53_1 : PLift (cut 67 53 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_53_2 : PLift (cut 67 53 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_53_3 : PLift (rest 67 53 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_53 : Rows 67 53 54 := single (bind c_67_53_0.down (bind c_67_53_1.down (bind c_67_53_2.down c_67_53_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_58_0 : PLift (cut 67 58 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_58_1 : PLift (cut 67 58 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_58_2 : PLift (cut 67 58 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_58_3 : PLift (cut 67 58 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_58_4 : PLift (rest 67 58 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_58 : Rows 67 58 59 := single (bind c_67_58_0.down (bind c_67_58_1.down (bind c_67_58_2.down (bind c_67_58_3.down c_67_58_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_109_0 : PLift (cut 67 109 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_109_1 : PLift (rest 67 109 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_109 : Rows 67 109 110 := single (bind c_67_109_0.down c_67_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_14_0 : PLift (cut 68 14 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_14_1 : PLift (rest 68 14 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_14 : Rows 68 14 15 := single (bind c_68_14_0.down c_68_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_23_0 : PLift (cut 68 23 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_23_1 : PLift (cut 68 23 17 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_23_2 : PLift (rest 68 23 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_23 : Rows 68 23 24 := single (bind c_68_23_0.down (bind c_68_23_1.down c_68_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_45_0 : PLift (cut 68 45 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_45_1 : PLift (cut 68 45 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_45_2 : PLift (rest 68 45 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_45 : Rows 68 45 46 := single (bind c_68_45_0.down (bind c_68_45_1.down c_68_45_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_72 : PLift (many 68 72 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_72 : Rows 68 72 74 := block c_68_72.down

end KThree.SupportBatch3
