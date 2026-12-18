import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_0_0 : PLift (cut 34 0 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_0_1 : PLift (rest 34 0 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_0 : Rows 34 0 1 := single (bind c_34_0_0.down c_34_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_6 : PLift (many 34 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_6 : Rows 34 6 8 := block c_34_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_12 : PLift (many 34 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_12 : Rows 34 12 13 := block c_34_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_35_0 : PLift (cut 34 35 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_35_1 : PLift (cut 34 35 27 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_35_2 : PLift (cut 34 35 37 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_35_3 : PLift (rest 34 35 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_35 : Rows 34 35 36 := single (bind c_34_35_0.down (bind c_34_35_1.down (bind c_34_35_2.down c_34_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_54 : PLift (many 34 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_54 : Rows 34 54 55 := block c_34_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_56_0 : PLift (cut 34 56 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_56_1 : PLift (rest 34 56 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_56 : Rows 34 56 57 := single (bind c_34_56_0.down c_34_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_63_0 : PLift (cut 34 63 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_63_1 : PLift (cut 34 63 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_63_2 : PLift (cut 34 63 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_63_3 : PLift (rest 34 63 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_63 : Rows 34 63 64 := single (bind c_34_63_0.down (bind c_34_63_1.down (bind c_34_63_2.down c_34_63_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_95 : PLift (many 34 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_95 : Rows 34 95 96 := block c_34_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_100 : PLift (many 34 100 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_100 : Rows 34 100 102 := block c_34_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_105_0 : PLift (cut 34 105 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_105_1 : PLift (rest 34 105 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_105 : Rows 34 105 106 := single (bind c_34_105_0.down c_34_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_107 : PLift (many 34 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_107 : Rows 34 107 108 := block c_34_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_15_0 : PLift (cut 35 15 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_15_1 : PLift (cut 35 15 32 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_15_2 : PLift (rest 35 15 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_15 : Rows 35 15 16 := single (bind c_35_15_0.down (bind c_35_15_1.down c_35_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_21_0 : PLift (cut 35 21 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_21_1 : PLift (cut 35 21 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_21_2 : PLift (cut 35 21 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_21_3 : PLift (cut 35 21 23 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_21_4 : PLift (rest 35 21 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_21 : Rows 35 21 22 := single (bind c_35_21_0.down (bind c_35_21_1.down (bind c_35_21_2.down (bind c_35_21_3.down c_35_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_41 : PLift (many 35 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_41 : Rows 35 41 42 := block c_35_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_58_0 : PLift (cut 35 58 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_58_1 : PLift (rest 35 58 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_58 : Rows 35 58 59 := single (bind c_35_58_0.down c_35_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_6 : PLift (many 36 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_6 : Rows 36 6 7 := block c_36_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_24_0 : PLift (cut 36 24 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_24_1 : PLift (cut 36 24 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_24_2 : PLift (rest 36 24 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_24 : Rows 36 24 25 := single (bind c_36_24_0.down (bind c_36_24_1.down c_36_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_36_0 : PLift (cut 36 36 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_36_1 : PLift (cut 36 36 6 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_36_2 : PLift (cut 36 36 21 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_36_3 : PLift (rest 36 36 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_36 : Rows 36 36 37 := single (bind c_36_36_0.down (bind c_36_36_1.down (bind c_36_36_2.down c_36_36_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_38_0 : PLift (cut 36 38 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_38_1 : PLift (cut 36 38 13 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_38_2 : PLift (cut 36 38 41 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_38_3 : PLift (rest 36 38 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_38 : Rows 36 38 39 := single (bind c_36_38_0.down (bind c_36_38_1.down (bind c_36_38_2.down c_36_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_45_0 : PLift (cut 36 45 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_45_1 : PLift (rest 36 45 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_45 : Rows 36 45 46 := single (bind c_36_45_0.down c_36_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_50 : PLift (many 36 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_50 : Rows 36 50 51 := block c_36_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_68_0 : PLift (cut 36 68 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_68_1 : PLift (cut 36 68 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_68_2 : PLift (rest 36 68 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_68 : Rows 36 68 69 := single (bind c_36_68_0.down (bind c_36_68_1.down c_36_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_78_0 : PLift (cut 36 78 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_78_1 : PLift (cut 36 78 15 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_78_2 : PLift (rest 36 78 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_78 : Rows 36 78 79 := single (bind c_36_78_0.down (bind c_36_78_1.down c_36_78_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_84 : PLift (many 36 84 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_84 : Rows 36 84 88 := block c_36_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_99 : PLift (many 36 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_99 : Rows 36 99 100 := block c_36_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_5_0 : PLift (cut 37 5 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_5_1 : PLift (cut 37 5 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_5_2 : PLift (cut 37 5 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_5_3 : PLift (cut 37 5 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_5_4 : PLift (cut 37 5 32 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_5_5 : PLift (rest 37 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_5 : Rows 37 5 6 := single (bind c_37_5_0.down (bind c_37_5_1.down (bind c_37_5_2.down (bind c_37_5_3.down (bind c_37_5_4.down c_37_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_36_0 : PLift (cut 37 36 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_36_1 : PLift (cut 37 36 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_36_2 : PLift (cut 37 36 24 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_36_3 : PLift (cut 37 36 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_36_4 : PLift (cut 37 36 40 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_36_5 : PLift (rest 37 36 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_36 : Rows 37 36 37 := single (bind c_37_36_0.down (bind c_37_36_1.down (bind c_37_36_2.down (bind c_37_36_3.down (bind c_37_36_4.down c_37_36_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_37_0 : PLift (cut 37 37 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_37_1 : PLift (cut 37 37 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_37_2 : PLift (cut 37 37 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_37_3 : PLift (cut 37 37 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_37_4 : PLift (cut 37 37 21 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_37_5 : PLift (rest 37 37 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_37 : Rows 37 37 38 := single (bind c_37_37_0.down (bind c_37_37_1.down (bind c_37_37_2.down (bind c_37_37_3.down (bind c_37_37_4.down c_37_37_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_38_0 : PLift (cut 37 38 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_38_1 : PLift (cut 37 38 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_38_2 : PLift (cut 37 38 3 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_38_3 : PLift (cut 37 38 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_38_4 : PLift (rest 37 38 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_38 : Rows 37 38 39 := single (bind c_37_38_0.down (bind c_37_38_1.down (bind c_37_38_2.down (bind c_37_38_3.down c_37_38_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_0 : PLift (cut 37 63 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_1 : PLift (cut 37 63 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_2 : PLift (cut 37 63 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_3 : PLift (cut 37 63 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_4 : PLift (cut 37 63 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_5 : PLift (cut 37 63 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_6 : PLift (cut 37 63 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_63_7 : PLift (rest 37 63 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_63 : Rows 37 63 64 := single (bind c_37_63_0.down (bind c_37_63_1.down (bind c_37_63_2.down (bind c_37_63_3.down (bind c_37_63_4.down (bind c_37_63_5.down (bind c_37_63_6.down c_37_63_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_66_0 : PLift (cut 37 66 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_66_1 : PLift (cut 37 66 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_66_2 : PLift (cut 37 66 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_66_3 : PLift (cut 37 66 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_66_4 : PLift (cut 37 66 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_66_5 : PLift (cut 37 66 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_66_6 : PLift (rest 37 66 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_66 : Rows 37 66 67 := single (bind c_37_66_0.down (bind c_37_66_1.down (bind c_37_66_2.down (bind c_37_66_3.down (bind c_37_66_4.down (bind c_37_66_5.down c_37_66_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_0 : PLift (cut 37 72 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_1 : PLift (cut 37 72 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_2 : PLift (cut 37 72 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_3 : PLift (cut 37 72 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_4 : PLift (cut 37 72 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_5 : PLift (cut 37 72 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_6 : PLift (cut 37 72 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_7 : PLift (cut 37 72 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_72_8 : PLift (rest 37 72 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_72 : Rows 37 72 73 := single (bind c_37_72_0.down (bind c_37_72_1.down (bind c_37_72_2.down (bind c_37_72_3.down (bind c_37_72_4.down (bind c_37_72_5.down (bind c_37_72_6.down (bind c_37_72_7.down c_37_72_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_90_0 : PLift (cut 37 90 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_90_1 : PLift (cut 37 90 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_90_2 : PLift (cut 37 90 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_90_3 : PLift (rest 37 90 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_90 : Rows 37 90 91 := single (bind c_37_90_0.down (bind c_37_90_1.down (bind c_37_90_2.down c_37_90_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_18_0 : PLift (cut 38 18 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_18_1 : PLift (rest 38 18 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_18 : Rows 38 18 19 := single (bind c_38_18_0.down c_38_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_0 : PLift (cut 38 21 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_1 : PLift (cut 38 21 2 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_2 : PLift (cut 38 21 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_3 : PLift (cut 38 21 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_4 : PLift (cut 38 21 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_5 : PLift (cut 38 21 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_6 : PLift (cut 38 21 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_7 : PLift (cut 38 21 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_21_8 : PLift (rest 38 21 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_21 : Rows 38 21 22 := single (bind c_38_21_0.down (bind c_38_21_1.down (bind c_38_21_2.down (bind c_38_21_3.down (bind c_38_21_4.down (bind c_38_21_5.down (bind c_38_21_6.down (bind c_38_21_7.down c_38_21_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_29_0 : PLift (cut 38 29 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_29_1 : PLift (cut 38 29 15 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_29_2 : PLift (rest 38 29 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_29 : Rows 38 29 30 := single (bind c_38_29_0.down (bind c_38_29_1.down c_38_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_57_0 : PLift (cut 38 57 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_57_1 : PLift (cut 38 57 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_57_2 : PLift (cut 38 57 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_57_3 : PLift (cut 38 57 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_57_4 : PLift (rest 38 57 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_57 : Rows 38 57 58 := single (bind c_38_57_0.down (bind c_38_57_1.down (bind c_38_57_2.down (bind c_38_57_3.down c_38_57_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_63_0 : PLift (cut 38 63 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_63_1 : PLift (cut 38 63 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_63_2 : PLift (cut 38 63 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_63_3 : PLift (cut 38 63 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_63_4 : PLift (cut 38 63 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_63_5 : PLift (cut 38 63 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_63_6 : PLift (rest 38 63 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_63 : Rows 38 63 64 := single (bind c_38_63_0.down (bind c_38_63_1.down (bind c_38_63_2.down (bind c_38_63_3.down (bind c_38_63_4.down (bind c_38_63_5.down c_38_63_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_76 : PLift (many 38 76 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_76 : Rows 38 76 78 := block c_38_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_92_0 : PLift (cut 38 92 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_92_1 : PLift (rest 38 92 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_92 : Rows 38 92 93 := single (bind c_38_92_0.down c_38_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_99 : PLift (many 38 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_99 : Rows 38 99 100 := block c_38_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_12_0 : PLift (cut 39 12 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_12_1 : PLift (cut 39 12 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_12_2 : PLift (cut 39 12 12 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_12_3 : PLift (cut 39 12 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_12_4 : PLift (rest 39 12 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_12 : Rows 39 12 13 := single (bind c_39_12_0.down (bind c_39_12_1.down (bind c_39_12_2.down (bind c_39_12_3.down c_39_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_36_0 : PLift (cut 39 36 0 46 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_36_1 : PLift (rest 39 36 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_36 : Rows 39 36 37 := single (bind c_39_36_0.down c_39_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_51_0 : PLift (cut 39 51 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_51_1 : PLift (rest 39 51 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_51 : Rows 39 51 52 := single (bind c_39_51_0.down c_39_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_54 : PLift (many 39 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_54 : Rows 39 54 55 := block c_39_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_9_0 : PLift (cut 40 9 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_9_1 : PLift (rest 40 9 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_9 : Rows 40 9 10 := single (bind c_40_9_0.down c_40_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_13_0 : PLift (cut 40 13 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_13_1 : PLift (cut 40 13 12 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_13_2 : PLift (rest 40 13 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_13 : Rows 40 13 14 := single (bind c_40_13_0.down (bind c_40_13_1.down c_40_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_14_0 : PLift (cut 40 14 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_14_1 : PLift (rest 40 14 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_14 : Rows 40 14 15 := single (bind c_40_14_0.down c_40_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_51_0 : PLift (cut 40 51 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_51_1 : PLift (rest 40 51 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_51 : Rows 40 51 52 := single (bind c_40_51_0.down c_40_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_54 : PLift (many 40 54 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_54 : Rows 40 54 57 := block c_40_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_64_0 : PLift (cut 40 64 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_64_1 : PLift (cut 40 64 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_64_2 : PLift (cut 40 64 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_64_3 : PLift (cut 40 64 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_64_4 : PLift (cut 40 64 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_64_5 : PLift (rest 40 64 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_64 : Rows 40 64 65 := single (bind c_40_64_0.down (bind c_40_64_1.down (bind c_40_64_2.down (bind c_40_64_3.down (bind c_40_64_4.down c_40_64_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_66_0 : PLift (cut 40 66 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_66_1 : PLift (cut 40 66 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_66_2 : PLift (cut 40 66 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_66_3 : PLift (cut 40 66 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_66_4 : PLift (cut 40 66 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_66_5 : PLift (rest 40 66 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_66 : Rows 40 66 67 := single (bind c_40_66_0.down (bind c_40_66_1.down (bind c_40_66_2.down (bind c_40_66_3.down (bind c_40_66_4.down c_40_66_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_68_0 : PLift (cut 40 68 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_68_1 : PLift (rest 40 68 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_68 : Rows 40 68 69 := single (bind c_40_68_0.down c_40_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_70_0 : PLift (cut 40 70 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_70_1 : PLift (cut 40 70 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_70_2 : PLift (cut 40 70 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_70_3 : PLift (cut 40 70 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_70_4 : PLift (rest 40 70 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_70 : Rows 40 70 71 := single (bind c_40_70_0.down (bind c_40_70_1.down (bind c_40_70_2.down (bind c_40_70_3.down c_40_70_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_72_0 : PLift (cut 40 72 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_72_1 : PLift (rest 40 72 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_72 : Rows 40 72 73 := single (bind c_40_72_0.down c_40_72_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_77 : PLift (many 40 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_77 : Rows 40 77 78 := block c_40_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_87 : PLift (many 40 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_87 : Rows 40 87 89 := block c_40_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_6_0 : PLift (cut 41 6 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_6_1 : PLift (rest 41 6 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_6 : Rows 41 6 7 := single (bind c_41_6_0.down c_41_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_10_0 : PLift (cut 41 10 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_10_1 : PLift (cut 41 10 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_10_2 : PLift (cut 41 10 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_10_3 : PLift (rest 41 10 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_10 : Rows 41 10 11 := single (bind c_41_10_0.down (bind c_41_10_1.down (bind c_41_10_2.down c_41_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_14_0 : PLift (cut 41 14 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_14_1 : PLift (cut 41 14 11 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_14_2 : PLift (rest 41 14 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_14 : Rows 41 14 15 := single (bind c_41_14_0.down (bind c_41_14_1.down c_41_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_65_0 : PLift (cut 41 65 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_65_1 : PLift (cut 41 65 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_65_2 : PLift (rest 41 65 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_65 : Rows 41 65 66 := single (bind c_41_65_0.down (bind c_41_65_1.down c_41_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_100 : PLift (many 41 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_100 : Rows 41 100 101 := block c_41_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_12_0 : PLift (cut 42 12 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_12_1 : PLift (rest 42 12 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_12 : Rows 42 12 13 := single (bind c_42_12_0.down c_42_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_17_0 : PLift (cut 42 17 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_17_1 : PLift (cut 42 17 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_17_2 : PLift (rest 42 17 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_17 : Rows 42 17 18 := single (bind c_42_17_0.down (bind c_42_17_1.down c_42_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_19_0 : PLift (cut 42 19 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_19_1 : PLift (cut 42 19 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_19_2 : PLift (rest 42 19 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_19 : Rows 42 19 20 := single (bind c_42_19_0.down (bind c_42_19_1.down c_42_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_30_0 : PLift (cut 42 30 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_30_1 : PLift (cut 42 30 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_30_2 : PLift (rest 42 30 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_30 : Rows 42 30 31 := single (bind c_42_30_0.down (bind c_42_30_1.down c_42_30_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_31_0 : PLift (cut 42 31 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_31_1 : PLift (cut 42 31 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_31_2 : PLift (cut 42 31 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_31_3 : PLift (cut 42 31 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_31_4 : PLift (rest 42 31 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_31 : Rows 42 31 32 := single (bind c_42_31_0.down (bind c_42_31_1.down (bind c_42_31_2.down (bind c_42_31_3.down c_42_31_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_34_0 : PLift (cut 42 34 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_34_1 : PLift (cut 42 34 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_34_2 : PLift (cut 42 34 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_34_3 : PLift (rest 42 34 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_34 : Rows 42 34 35 := single (bind c_42_34_0.down (bind c_42_34_1.down (bind c_42_34_2.down c_42_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_40_0 : PLift (cut 42 40 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_40_1 : PLift (cut 42 40 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_40_2 : PLift (rest 42 40 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_40 : Rows 42 40 41 := single (bind c_42_40_0.down (bind c_42_40_1.down c_42_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_54 : PLift (many 42 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_54 : Rows 42 54 55 := block c_42_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_65_0 : PLift (cut 42 65 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_65_1 : PLift (cut 42 65 15 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_65_2 : PLift (cut 42 65 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_65_3 : PLift (rest 42 65 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_65 : Rows 42 65 66 := single (bind c_42_65_0.down (bind c_42_65_1.down (bind c_42_65_2.down c_42_65_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_74_0 : PLift (cut 42 74 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_74_1 : PLift (cut 42 74 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_74_2 : PLift (cut 42 74 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_74_3 : PLift (cut 42 74 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_74_4 : PLift (rest 42 74 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_74 : Rows 42 74 75 := single (bind c_42_74_0.down (bind c_42_74_1.down (bind c_42_74_2.down (bind c_42_74_3.down c_42_74_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_78 : PLift (many 42 78 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_78 : Rows 42 78 80 := block c_42_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_104_0 : PLift (cut 42 104 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_104_1 : PLift (rest 42 104 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_104 : Rows 42 104 105 := single (bind c_42_104_0.down c_42_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_114_0 : PLift (cut 42 114 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_114_1 : PLift (cut 42 114 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_114_2 : PLift (rest 42 114 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_114 : Rows 42 114 115 := single (bind c_42_114_0.down (bind c_42_114_1.down c_42_114_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_3_0 : PLift (cut 43 3 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_3_1 : PLift (rest 43 3 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_3 : Rows 43 3 4 := single (bind c_43_3_0.down c_43_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_34_0 : PLift (cut 43 34 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_34_1 : PLift (cut 43 34 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_34_2 : PLift (cut 43 34 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_34_3 : PLift (cut 43 34 31 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_34_4 : PLift (rest 43 34 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_34 : Rows 43 34 35 := single (bind c_43_34_0.down (bind c_43_34_1.down (bind c_43_34_2.down (bind c_43_34_3.down c_43_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_67_0 : PLift (cut 43 67 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_67_1 : PLift (cut 43 67 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_67_2 : PLift (rest 43 67 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_67 : Rows 43 67 68 := single (bind c_43_67_0.down (bind c_43_67_1.down c_43_67_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_0 : PLift (cut 43 72 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_1 : PLift (cut 43 72 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_2 : PLift (cut 43 72 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_3 : PLift (cut 43 72 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_4 : PLift (cut 43 72 21 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_5 : PLift (cut 43 72 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_6 : PLift (cut 43 72 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_7 : PLift (cut 43 72 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_72_8 : PLift (rest 43 72 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_72 : Rows 43 72 73 := single (bind c_43_72_0.down (bind c_43_72_1.down (bind c_43_72_2.down (bind c_43_72_3.down (bind c_43_72_4.down (bind c_43_72_5.down (bind c_43_72_6.down (bind c_43_72_7.down c_43_72_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_82 : PLift (many 43 82 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_82 : Rows 43 82 83 := block c_43_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_98_0 : PLift (cut 43 98 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_98_1 : PLift (rest 43 98 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_98 : Rows 43 98 99 := single (bind c_43_98_0.down c_43_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_99_0 : PLift (cut 43 99 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_99_1 : PLift (rest 43 99 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_99 : Rows 43 99 100 := single (bind c_43_99_0.down c_43_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_0 : PLift (cut 44 6 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_1 : PLift (cut 44 6 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_2 : PLift (cut 44 6 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_3 : PLift (cut 44 6 15 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_4 : PLift (cut 44 6 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_5 : PLift (cut 44 6 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_6 : PLift (cut 44 6 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_7 : PLift (cut 44 6 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_6_8 : PLift (rest 44 6 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_6 : Rows 44 6 7 := single (bind c_44_6_0.down (bind c_44_6_1.down (bind c_44_6_2.down (bind c_44_6_3.down (bind c_44_6_4.down (bind c_44_6_5.down (bind c_44_6_6.down (bind c_44_6_7.down c_44_6_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_7_0 : PLift (cut 44 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_7_1 : PLift (cut 44 7 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_7_2 : PLift (cut 44 7 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_7_3 : PLift (cut 44 7 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_7_4 : PLift (cut 44 7 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_7_5 : PLift (cut 44 7 33 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_7_6 : PLift (rest 44 7 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_7 : Rows 44 7 8 := single (bind c_44_7_0.down (bind c_44_7_1.down (bind c_44_7_2.down (bind c_44_7_3.down (bind c_44_7_4.down (bind c_44_7_5.down c_44_7_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_27_0 : PLift (cut 44 27 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_27_1 : PLift (cut 44 27 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_27_2 : PLift (cut 44 27 7 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_27_3 : PLift (cut 44 27 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_27_4 : PLift (rest 44 27 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_27 : Rows 44 27 28 := single (bind c_44_27_0.down (bind c_44_27_1.down (bind c_44_27_2.down (bind c_44_27_3.down c_44_27_4.down))))

end KThree.SupportBatch3
