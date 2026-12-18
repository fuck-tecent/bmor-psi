import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_1_0 : PLift (cut 34 1 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_1_1 : PLift (cut 34 1 29 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_1_2 : PLift (rest 34 1 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_1 : Rows 34 1 2 := single (bind c_34_1_0.down (bind c_34_1_1.down c_34_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_9 : PLift (many 34 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_9 : Rows 34 9 10 := block c_34_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_14_0 : PLift (cut 34 14 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_14_1 : PLift (cut 34 14 19 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_14_2 : PLift (rest 34 14 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_14 : Rows 34 14 15 := single (bind c_34_14_0.down (bind c_34_14_1.down c_34_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_18_0 : PLift (cut 34 18 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_18_1 : PLift (cut 34 18 28 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_18_2 : PLift (rest 34 18 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_18 : Rows 34 18 19 := single (bind c_34_18_0.down (bind c_34_18_1.down c_34_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_24_0 : PLift (cut 34 24 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_24_1 : PLift (cut 34 24 13 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_24_2 : PLift (rest 34 24 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_24 : Rows 34 24 25 := single (bind c_34_24_0.down (bind c_34_24_1.down c_34_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_28_0 : PLift (cut 34 28 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_28_1 : PLift (cut 34 28 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_28_2 : PLift (rest 34 28 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_28 : Rows 34 28 29 := single (bind c_34_28_0.down (bind c_34_28_1.down c_34_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_37_0 : PLift (cut 34 37 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_37_1 : PLift (cut 34 37 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_37_2 : PLift (cut 34 37 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_37_3 : PLift (cut 34 37 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_37_4 : PLift (cut 34 37 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_37_5 : PLift (rest 34 37 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_37 : Rows 34 37 38 := single (bind c_34_37_0.down (bind c_34_37_1.down (bind c_34_37_2.down (bind c_34_37_3.down (bind c_34_37_4.down c_34_37_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_42_0 : PLift (cut 34 42 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_42_1 : PLift (rest 34 42 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_42 : Rows 34 42 43 := single (bind c_34_42_0.down c_34_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_45_0 : PLift (cut 34 45 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_45_1 : PLift (cut 34 45 11 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_45_2 : PLift (rest 34 45 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_45 : Rows 34 45 46 := single (bind c_34_45_0.down (bind c_34_45_1.down c_34_45_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_52_0 : PLift (cut 34 52 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_52_1 : PLift (cut 34 52 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_52_2 : PLift (rest 34 52 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_52 : Rows 34 52 53 := single (bind c_34_52_0.down (bind c_34_52_1.down c_34_52_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_70_0 : PLift (cut 34 70 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_70_1 : PLift (rest 34 70 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_70 : Rows 34 70 71 := single (bind c_34_70_0.down c_34_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_80 : PLift (many 34 80 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_80 : Rows 34 80 81 := block c_34_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_84 : PLift (many 34 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_84 : Rows 34 84 85 := block c_34_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_23_0 : PLift (cut 35 23 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_23_1 : PLift (cut 35 23 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_23_2 : PLift (rest 35 23 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_23 : Rows 35 23 24 := single (bind c_35_23_0.down (bind c_35_23_1.down c_35_23_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_29_0 : PLift (cut 35 29 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_29_1 : PLift (cut 35 29 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_29_2 : PLift (cut 35 29 26 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_29_3 : PLift (rest 35 29 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_29 : Rows 35 29 30 := single (bind c_35_29_0.down (bind c_35_29_1.down (bind c_35_29_2.down c_35_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_36_0 : PLift (cut 35 36 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_36_1 : PLift (cut 35 36 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_36_2 : PLift (rest 35 36 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_36 : Rows 35 36 37 := single (bind c_35_36_0.down (bind c_35_36_1.down c_35_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_52_0 : PLift (cut 35 52 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_52_1 : PLift (rest 35 52 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_52 : Rows 35 52 53 := single (bind c_35_52_0.down c_35_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_53 : PLift (many 35 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_53 : Rows 35 53 54 := block c_35_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_71_0 : PLift (cut 35 71 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_71_1 : PLift (cut 35 71 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_71_2 : PLift (cut 35 71 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_71_3 : PLift (rest 35 71 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_71 : Rows 35 71 72 := single (bind c_35_71_0.down (bind c_35_71_1.down (bind c_35_71_2.down c_35_71_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_84_0 : PLift (cut 35 84 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_84_1 : PLift (rest 35 84 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_84 : Rows 35 84 85 := single (bind c_35_84_0.down c_35_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_103_0 : PLift (cut 35 103 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_103_1 : PLift (rest 35 103 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_103 : Rows 35 103 104 := single (bind c_35_103_0.down c_35_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_2_0 : PLift (cut 36 2 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_2_1 : PLift (cut 36 2 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_2_2 : PLift (cut 36 2 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_2_3 : PLift (rest 36 2 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_2 : Rows 36 2 3 := single (bind c_36_2_0.down (bind c_36_2_1.down (bind c_36_2_2.down c_36_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_3 : PLift (many 36 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_3 : Rows 36 3 4 := block c_36_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_11_0 : PLift (cut 36 11 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_11_1 : PLift (cut 36 11 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_11_2 : PLift (cut 36 11 4 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_11_3 : PLift (cut 36 11 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_11_4 : PLift (cut 36 11 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_11_5 : PLift (cut 36 11 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_11_6 : PLift (rest 36 11 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_11 : Rows 36 11 12 := single (bind c_36_11_0.down (bind c_36_11_1.down (bind c_36_11_2.down (bind c_36_11_3.down (bind c_36_11_4.down (bind c_36_11_5.down c_36_11_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_108 : PLift (many 36 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_108 : Rows 36 108 109 := block c_36_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_2_0 : PLift (cut 37 2 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_2_1 : PLift (cut 37 2 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_2_2 : PLift (cut 37 2 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_2_3 : PLift (cut 37 2 22 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_2_4 : PLift (cut 37 2 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_2_5 : PLift (rest 37 2 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_2 : Rows 37 2 3 := single (bind c_37_2_0.down (bind c_37_2_1.down (bind c_37_2_2.down (bind c_37_2_3.down (bind c_37_2_4.down c_37_2_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_39_0 : PLift (cut 37 39 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_39_1 : PLift (cut 37 39 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_39_2 : PLift (cut 37 39 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_39_3 : PLift (cut 37 39 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_39_4 : PLift (rest 37 39 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_39 : Rows 37 39 40 := single (bind c_37_39_0.down (bind c_37_39_1.down (bind c_37_39_2.down (bind c_37_39_3.down c_37_39_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_42 : PLift (many 37 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_42 : Rows 37 42 43 := block c_37_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_99 : PLift (many 37 99 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_99 : Rows 37 99 101 := block c_37_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_101 : PLift (many 37 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_101 : Rows 37 101 102 := block c_37_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_108_0 : PLift (cut 37 108 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_108_1 : PLift (rest 37 108 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_108 : Rows 37 108 109 := single (bind c_37_108_0.down c_37_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_11_0 : PLift (cut 38 11 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_11_1 : PLift (cut 38 11 1 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_11_2 : PLift (cut 38 11 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_11_3 : PLift (cut 38 11 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_11_4 : PLift (cut 38 11 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_11_5 : PLift (cut 38 11 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_11_6 : PLift (rest 38 11 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_11 : Rows 38 11 12 := single (bind c_38_11_0.down (bind c_38_11_1.down (bind c_38_11_2.down (bind c_38_11_3.down (bind c_38_11_4.down (bind c_38_11_5.down c_38_11_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_13_0 : PLift (cut 38 13 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_13_1 : PLift (cut 38 13 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_13_2 : PLift (cut 38 13 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_13_3 : PLift (cut 38 13 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_13_4 : PLift (rest 38 13 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_13 : Rows 38 13 14 := single (bind c_38_13_0.down (bind c_38_13_1.down (bind c_38_13_2.down (bind c_38_13_3.down c_38_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_31_0 : PLift (cut 38 31 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_31_1 : PLift (cut 38 31 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_31_2 : PLift (cut 38 31 26 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_31_3 : PLift (rest 38 31 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_31 : Rows 38 31 32 := single (bind c_38_31_0.down (bind c_38_31_1.down (bind c_38_31_2.down c_38_31_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_34_0 : PLift (cut 38 34 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_34_1 : PLift (cut 38 34 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_34_2 : PLift (cut 38 34 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_34_3 : PLift (cut 38 34 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_34_4 : PLift (cut 38 34 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_34_5 : PLift (cut 38 34 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_34_6 : PLift (rest 38 34 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_34 : Rows 38 34 35 := single (bind c_38_34_0.down (bind c_38_34_1.down (bind c_38_34_2.down (bind c_38_34_3.down (bind c_38_34_4.down (bind c_38_34_5.down c_38_34_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_36_0 : PLift (cut 38 36 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_36_1 : PLift (cut 38 36 15 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_36_2 : PLift (rest 38 36 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_36 : Rows 38 36 37 := single (bind c_38_36_0.down (bind c_38_36_1.down c_38_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_39_0 : PLift (cut 38 39 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_39_1 : PLift (cut 38 39 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_39_2 : PLift (rest 38 39 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_39 : Rows 38 39 40 := single (bind c_38_39_0.down (bind c_38_39_1.down c_38_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_40 : PLift (many 38 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_40 : Rows 38 40 41 := block c_38_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_0 : PLift (cut 38 50 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_1 : PLift (cut 38 50 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_2 : PLift (cut 38 50 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_3 : PLift (cut 38 50 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_4 : PLift (cut 38 50 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_5 : PLift (cut 38 50 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_6 : PLift (cut 38 50 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_50_7 : PLift (rest 38 50 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_50 : Rows 38 50 51 := single (bind c_38_50_0.down (bind c_38_50_1.down (bind c_38_50_2.down (bind c_38_50_3.down (bind c_38_50_4.down (bind c_38_50_5.down (bind c_38_50_6.down c_38_50_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_51_0 : PLift (cut 38 51 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_51_1 : PLift (cut 38 51 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_51_2 : PLift (cut 38 51 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_51_3 : PLift (cut 38 51 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_51_4 : PLift (rest 38 51 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_51 : Rows 38 51 52 := single (bind c_38_51_0.down (bind c_38_51_1.down (bind c_38_51_2.down (bind c_38_51_3.down c_38_51_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_0 : PLift (cut 38 73 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_1 : PLift (cut 38 73 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_2 : PLift (cut 38 73 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_3 : PLift (cut 38 73 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_4 : PLift (cut 38 73 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_5 : PLift (cut 38 73 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_6 : PLift (cut 38 73 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_7 : PLift (cut 38 73 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_8 : PLift (cut 38 73 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_9 : PLift (cut 38 73 14 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_10 : PLift (cut 38 73 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_11 : PLift (cut 38 73 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_73_12 : PLift (rest 38 73 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_73 : Rows 38 73 74 := single (bind c_38_73_0.down (bind c_38_73_1.down (bind c_38_73_2.down (bind c_38_73_3.down (bind c_38_73_4.down (bind c_38_73_5.down (bind c_38_73_6.down (bind c_38_73_7.down (bind c_38_73_8.down (bind c_38_73_9.down (bind c_38_73_10.down (bind c_38_73_11.down c_38_73_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_91_0 : PLift (cut 38 91 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_91_1 : PLift (rest 38 91 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_91 : Rows 38 91 92 := single (bind c_38_91_0.down c_38_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_110 : PLift (many 38 110 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_110 : Rows 38 110 111 := block c_38_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_13_0 : PLift (cut 39 13 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_13_1 : PLift (rest 39 13 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_13 : Rows 39 13 14 := single (bind c_39_13_0.down c_39_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_53_0 : PLift (cut 39 53 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_53_1 : PLift (rest 39 53 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_53 : Rows 39 53 54 := single (bind c_39_53_0.down c_39_53_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_102 : PLift (many 39 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_102 : Rows 39 102 103 := block c_39_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_45 : PLift (many 40 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_45 : Rows 40 45 46 := block c_40_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_63_0 : PLift (cut 40 63 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_63_1 : PLift (cut 40 63 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_63_2 : PLift (cut 40 63 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_63_3 : PLift (cut 40 63 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_63_4 : PLift (cut 40 63 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_63_5 : PLift (cut 40 63 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_63_6 : PLift (rest 40 63 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_63 : Rows 40 63 64 := single (bind c_40_63_0.down (bind c_40_63_1.down (bind c_40_63_2.down (bind c_40_63_3.down (bind c_40_63_4.down (bind c_40_63_5.down c_40_63_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_67_0 : PLift (cut 40 67 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_67_1 : PLift (rest 40 67 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_67 : Rows 40 67 68 := single (bind c_40_67_0.down c_40_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_73_0 : PLift (cut 40 73 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_73_1 : PLift (cut 40 73 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_73_2 : PLift (cut 40 73 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_73_3 : PLift (cut 40 73 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_73_4 : PLift (rest 40 73 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_73 : Rows 40 73 74 := single (bind c_40_73_0.down (bind c_40_73_1.down (bind c_40_73_2.down (bind c_40_73_3.down c_40_73_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_74_0 : PLift (cut 40 74 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_74_1 : PLift (cut 40 74 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_74_2 : PLift (cut 40 74 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_74_3 : PLift (rest 40 74 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_74 : Rows 40 74 75 := single (bind c_40_74_0.down (bind c_40_74_1.down (bind c_40_74_2.down c_40_74_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_97 : PLift (many 40 97 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_97 : Rows 40 97 99 := block c_40_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_113_0 : PLift (cut 40 113 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_113_1 : PLift (rest 40 113 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_113 : Rows 40 113 114 := single (bind c_40_113_0.down c_40_113_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_21_0 : PLift (cut 41 21 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_21_1 : PLift (cut 41 21 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_21_2 : PLift (cut 41 21 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_21_3 : PLift (cut 41 21 24 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_21_4 : PLift (cut 41 21 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_21_5 : PLift (rest 41 21 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_21 : Rows 41 21 22 := single (bind c_41_21_0.down (bind c_41_21_1.down (bind c_41_21_2.down (bind c_41_21_3.down (bind c_41_21_4.down c_41_21_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_0 : PLift (cut 41 31 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_1 : PLift (cut 41 31 9 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_2 : PLift (cut 41 31 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_3 : PLift (cut 41 31 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_4 : PLift (cut 41 31 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_5 : PLift (cut 41 31 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_6 : PLift (cut 41 31 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_7 : PLift (cut 41 31 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_31_8 : PLift (rest 41 31 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_31 : Rows 41 31 32 := single (bind c_41_31_0.down (bind c_41_31_1.down (bind c_41_31_2.down (bind c_41_31_3.down (bind c_41_31_4.down (bind c_41_31_5.down (bind c_41_31_6.down (bind c_41_31_7.down c_41_31_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_34_0 : PLift (cut 41 34 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_34_1 : PLift (cut 41 34 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_34_2 : PLift (cut 41 34 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_34_3 : PLift (cut 41 34 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_34_4 : PLift (rest 41 34 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_34 : Rows 41 34 35 := single (bind c_41_34_0.down (bind c_41_34_1.down (bind c_41_34_2.down (bind c_41_34_3.down c_41_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_74_0 : PLift (cut 41 74 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_74_1 : PLift (cut 41 74 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_74_2 : PLift (cut 41 74 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_74_3 : PLift (rest 41 74 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_74 : Rows 41 74 75 := single (bind c_41_74_0.down (bind c_41_74_1.down (bind c_41_74_2.down c_41_74_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_104_0 : PLift (cut 41 104 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_104_1 : PLift (rest 41 104 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_104 : Rows 41 104 105 := single (bind c_41_104_0.down c_41_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_113 : PLift (many 41 113 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_113 : Rows 41 113 114 := block c_41_113.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_9 : PLift (many 42 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_9 : Rows 42 9 10 := block c_42_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_27_0 : PLift (cut 42 27 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_27_1 : PLift (rest 42 27 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_27 : Rows 42 27 28 := single (bind c_42_27_0.down c_42_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_47_0 : PLift (cut 42 47 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_47_1 : PLift (cut 42 47 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_47_2 : PLift (rest 42 47 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_47 : Rows 42 47 48 := single (bind c_42_47_0.down (bind c_42_47_1.down c_42_47_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_48 : PLift (many 42 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_48 : Rows 42 48 49 := block c_42_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_57_0 : PLift (cut 42 57 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_57_1 : PLift (rest 42 57 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_57 : Rows 42 57 58 := single (bind c_42_57_0.down c_42_57_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_84 : PLift (many 42 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_84 : Rows 42 84 85 := block c_42_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_90_0 : PLift (cut 42 90 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_90_1 : PLift (rest 42 90 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_90 : Rows 42 90 91 := single (bind c_42_90_0.down c_42_90_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_96 : PLift (many 42 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_96 : Rows 42 96 97 := block c_42_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_103 : PLift (many 42 103 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_103 : Rows 42 103 104 := block c_42_103.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_1_0 : PLift (cut 43 1 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_1_1 : PLift (cut 43 1 19 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_1_2 : PLift (rest 43 1 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_1 : Rows 43 1 2 := single (bind c_43_1_0.down (bind c_43_1_1.down c_43_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_6_0 : PLift (cut 43 6 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_6_1 : PLift (cut 43 6 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_6_2 : PLift (cut 43 6 12 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_6_3 : PLift (cut 43 6 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_6_4 : PLift (rest 43 6 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_6 : Rows 43 6 7 := single (bind c_43_6_0.down (bind c_43_6_1.down (bind c_43_6_2.down (bind c_43_6_3.down c_43_6_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_8_0 : PLift (cut 43 8 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_8_1 : PLift (rest 43 8 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_8 : Rows 43 8 9 := single (bind c_43_8_0.down c_43_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_9_0 : PLift (cut 43 9 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_9_1 : PLift (rest 43 9 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_9 : Rows 43 9 10 := single (bind c_43_9_0.down c_43_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_14_0 : PLift (cut 43 14 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_14_1 : PLift (cut 43 14 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_14_2 : PLift (cut 43 14 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_14_3 : PLift (cut 43 14 34 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_14_4 : PLift (rest 43 14 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_14 : Rows 43 14 15 := single (bind c_43_14_0.down (bind c_43_14_1.down (bind c_43_14_2.down (bind c_43_14_3.down c_43_14_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_15_0 : PLift (cut 43 15 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_15_1 : PLift (cut 43 15 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_15_2 : PLift (cut 43 15 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_15_3 : PLift (cut 43 15 24 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_15_4 : PLift (rest 43 15 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_15 : Rows 43 15 16 := single (bind c_43_15_0.down (bind c_43_15_1.down (bind c_43_15_2.down (bind c_43_15_3.down c_43_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_19_0 : PLift (cut 43 19 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_19_1 : PLift (cut 43 19 4 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_19_2 : PLift (cut 43 19 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_19_3 : PLift (cut 43 19 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_19_4 : PLift (cut 43 19 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_19_5 : PLift (cut 43 19 34 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_19_6 : PLift (rest 43 19 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_19 : Rows 43 19 20 := single (bind c_43_19_0.down (bind c_43_19_1.down (bind c_43_19_2.down (bind c_43_19_3.down (bind c_43_19_4.down (bind c_43_19_5.down c_43_19_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_24_0 : PLift (cut 43 24 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_24_1 : PLift (cut 43 24 6 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_24_2 : PLift (cut 43 24 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_24_3 : PLift (cut 43 24 34 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_24_4 : PLift (cut 43 24 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_24_5 : PLift (rest 43 24 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_24 : Rows 43 24 25 := single (bind c_43_24_0.down (bind c_43_24_1.down (bind c_43_24_2.down (bind c_43_24_3.down (bind c_43_24_4.down c_43_24_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_51_0 : PLift (cut 43 51 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_51_1 : PLift (rest 43 51 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_51 : Rows 43 51 52 := single (bind c_43_51_0.down c_43_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_75_0 : PLift (cut 43 75 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_75_1 : PLift (cut 43 75 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_75_2 : PLift (cut 43 75 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_75_3 : PLift (cut 43 75 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_75_4 : PLift (cut 43 75 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_75_5 : PLift (cut 43 75 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_75_6 : PLift (rest 43 75 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_75 : Rows 43 75 76 := single (bind c_43_75_0.down (bind c_43_75_1.down (bind c_43_75_2.down (bind c_43_75_3.down (bind c_43_75_4.down (bind c_43_75_5.down c_43_75_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_76_0 : PLift (cut 43 76 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_76_1 : PLift (cut 43 76 17 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_76_2 : PLift (rest 43 76 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_76 : Rows 43 76 77 := single (bind c_43_76_0.down (bind c_43_76_1.down c_43_76_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_84 : PLift (many 43 84 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_84 : Rows 43 84 86 := block c_43_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_93_0 : PLift (cut 43 93 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_93_1 : PLift (rest 43 93 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_93 : Rows 43 93 94 := single (bind c_43_93_0.down c_43_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_116_0 : PLift (cut 43 116 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_116_1 : PLift (rest 43 116 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_116 : Rows 43 116 117 := single (bind c_43_116_0.down c_43_116_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_15_0 : PLift (cut 44 15 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_15_1 : PLift (cut 44 15 10 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_15_2 : PLift (cut 44 15 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_15_3 : PLift (rest 44 15 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_15 : Rows 44 15 16 := single (bind c_44_15_0.down (bind c_44_15_1.down (bind c_44_15_2.down c_44_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_36_0 : PLift (cut 44 36 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_36_1 : PLift (cut 44 36 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_36_2 : PLift (cut 44 36 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_36_3 : PLift (rest 44 36 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_36 : Rows 44 36 37 := single (bind c_44_36_0.down (bind c_44_36_1.down (bind c_44_36_2.down c_44_36_3.down)))

end KThree.SupportBatch3
