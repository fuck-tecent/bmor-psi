import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_21 : PLift (many 45 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_21 : Rows 45 21 22 := block c_45_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_25_0 : PLift (cut 45 25 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_25_1 : PLift (cut 45 25 19 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_25_2 : PLift (cut 45 25 37 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_25_3 : PLift (rest 45 25 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_25 : Rows 45 25 26 := single (bind c_45_25_0.down (bind c_45_25_1.down (bind c_45_25_2.down c_45_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_30 : PLift (many 45 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_30 : Rows 45 30 31 := block c_45_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_32_0 : PLift (cut 45 32 0 44 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_32_1 : PLift (rest 45 32 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_32 : Rows 45 32 33 := single (bind c_45_32_0.down c_45_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_46_0 : PLift (cut 45 46 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_46_1 : PLift (cut 45 46 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_46_2 : PLift (cut 45 46 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_46_3 : PLift (cut 45 46 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_46_4 : PLift (rest 45 46 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_46 : Rows 45 46 47 := single (bind c_45_46_0.down (bind c_45_46_1.down (bind c_45_46_2.down (bind c_45_46_3.down c_45_46_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_61 : PLift (many 45 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_61 : Rows 45 61 62 := block c_45_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_65_0 : PLift (cut 45 65 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_65_1 : PLift (cut 45 65 18 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_65_2 : PLift (rest 45 65 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_65 : Rows 45 65 66 := single (bind c_45_65_0.down (bind c_45_65_1.down c_45_65_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_99 : PLift (many 45 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_99 : Rows 45 99 100 := block c_45_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_8_0 : PLift (cut 46 8 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_8_1 : PLift (rest 46 8 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_8 : Rows 46 8 9 := single (bind c_46_8_0.down c_46_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_10 : PLift (many 46 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_10 : Rows 46 10 11 := block c_46_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_110_0 : PLift (cut 46 110 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_110_1 : PLift (cut 46 110 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_110_2 : PLift (rest 46 110 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_110 : Rows 46 110 111 := single (bind c_46_110_0.down (bind c_46_110_1.down c_46_110_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_0 : PLift (cut 47 24 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_1 : PLift (cut 47 24 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_2 : PLift (cut 47 24 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_3 : PLift (cut 47 24 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_4 : PLift (cut 47 24 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_5 : PLift (cut 47 24 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_6 : PLift (cut 47 24 36 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_7 : PLift (cut 47 24 40 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_8 : PLift (cut 47 24 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_9 : PLift (cut 47 24 43 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_24_10 : PLift (rest 47 24 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_24 : Rows 47 24 25 := single (bind c_47_24_0.down (bind c_47_24_1.down (bind c_47_24_2.down (bind c_47_24_3.down (bind c_47_24_4.down (bind c_47_24_5.down (bind c_47_24_6.down (bind c_47_24_7.down (bind c_47_24_8.down (bind c_47_24_9.down c_47_24_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_32_0 : PLift (cut 47 32 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_32_1 : PLift (rest 47 32 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_32 : Rows 47 32 33 := single (bind c_47_32_0.down c_47_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_43_0 : PLift (cut 47 43 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_43_1 : PLift (cut 47 43 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_43_2 : PLift (cut 47 43 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_43_3 : PLift (cut 47 43 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_43_4 : PLift (cut 47 43 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_43_5 : PLift (cut 47 43 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_43_6 : PLift (rest 47 43 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_43 : Rows 47 43 44 := single (bind c_47_43_0.down (bind c_47_43_1.down (bind c_47_43_2.down (bind c_47_43_3.down (bind c_47_43_4.down (bind c_47_43_5.down c_47_43_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_78_0 : PLift (cut 47 78 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_78_1 : PLift (cut 47 78 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_78_2 : PLift (rest 47 78 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_78 : Rows 47 78 79 := single (bind c_47_78_0.down (bind c_47_78_1.down c_47_78_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_83_0 : PLift (cut 47 83 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_83_1 : PLift (cut 47 83 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_83_2 : PLift (rest 47 83 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_83 : Rows 47 83 84 := single (bind c_47_83_0.down (bind c_47_83_1.down c_47_83_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_84_0 : PLift (cut 47 84 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_84_1 : PLift (rest 47 84 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_84 : Rows 47 84 85 := single (bind c_47_84_0.down c_47_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_88_0 : PLift (cut 47 88 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_88_1 : PLift (cut 47 88 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_88_2 : PLift (cut 47 88 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_88_3 : PLift (rest 47 88 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_88 : Rows 47 88 89 := single (bind c_47_88_0.down (bind c_47_88_1.down (bind c_47_88_2.down c_47_88_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_101 : PLift (many 47 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_101 : Rows 47 101 102 := block c_47_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_20_0 : PLift (cut 48 20 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_20_1 : PLift (cut 48 20 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_20_2 : PLift (cut 48 20 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_20_3 : PLift (cut 48 20 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_20_4 : PLift (cut 48 20 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_20_5 : PLift (cut 48 20 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_20_6 : PLift (rest 48 20 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_20 : Rows 48 20 21 := single (bind c_48_20_0.down (bind c_48_20_1.down (bind c_48_20_2.down (bind c_48_20_3.down (bind c_48_20_4.down (bind c_48_20_5.down c_48_20_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_0 : PLift (cut 48 23 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_1 : PLift (cut 48 23 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_2 : PLift (cut 48 23 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_3 : PLift (cut 48 23 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_4 : PLift (cut 48 23 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_5 : PLift (cut 48 23 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_6 : PLift (cut 48 23 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_7 : PLift (cut 48 23 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_8 : PLift (cut 48 23 40 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_23_9 : PLift (rest 48 23 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_23 : Rows 48 23 24 := single (bind c_48_23_0.down (bind c_48_23_1.down (bind c_48_23_2.down (bind c_48_23_3.down (bind c_48_23_4.down (bind c_48_23_5.down (bind c_48_23_6.down (bind c_48_23_7.down (bind c_48_23_8.down c_48_23_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_35_0 : PLift (cut 48 35 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_35_1 : PLift (cut 48 35 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_35_2 : PLift (cut 48 35 19 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_35_3 : PLift (cut 48 35 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_35_4 : PLift (cut 48 35 35 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_35_5 : PLift (rest 48 35 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_35 : Rows 48 35 36 := single (bind c_48_35_0.down (bind c_48_35_1.down (bind c_48_35_2.down (bind c_48_35_3.down (bind c_48_35_4.down c_48_35_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_38_0 : PLift (cut 48 38 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_38_1 : PLift (rest 48 38 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_38 : Rows 48 38 39 := single (bind c_48_38_0.down c_48_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_41_0 : PLift (cut 48 41 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_41_1 : PLift (cut 48 41 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_41_2 : PLift (cut 48 41 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_41_3 : PLift (cut 48 41 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_41_4 : PLift (cut 48 41 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_41_5 : PLift (cut 48 41 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_41_6 : PLift (rest 48 41 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_41 : Rows 48 41 42 := single (bind c_48_41_0.down (bind c_48_41_1.down (bind c_48_41_2.down (bind c_48_41_3.down (bind c_48_41_4.down (bind c_48_41_5.down c_48_41_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_52_0 : PLift (cut 48 52 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_52_1 : PLift (cut 48 52 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_52_2 : PLift (cut 48 52 17 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_52_3 : PLift (rest 48 52 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_52 : Rows 48 52 53 := single (bind c_48_52_0.down (bind c_48_52_1.down (bind c_48_52_2.down c_48_52_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_55_0 : PLift (cut 48 55 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_55_1 : PLift (cut 48 55 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_55_2 : PLift (cut 48 55 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_55_3 : PLift (cut 48 55 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_55_4 : PLift (rest 48 55 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_55 : Rows 48 55 56 := single (bind c_48_55_0.down (bind c_48_55_1.down (bind c_48_55_2.down (bind c_48_55_3.down c_48_55_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_67_0 : PLift (cut 48 67 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_67_1 : PLift (cut 48 67 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_67_2 : PLift (cut 48 67 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_67_3 : PLift (rest 48 67 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_67 : Rows 48 67 68 := single (bind c_48_67_0.down (bind c_48_67_1.down (bind c_48_67_2.down c_48_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_80_0 : PLift (cut 48 80 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_80_1 : PLift (cut 48 80 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_80_2 : PLift (cut 48 80 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_80_3 : PLift (rest 48 80 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_80 : Rows 48 80 81 := single (bind c_48_80_0.down (bind c_48_80_1.down (bind c_48_80_2.down c_48_80_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_92_0 : PLift (cut 48 92 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_92_1 : PLift (rest 48 92 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_92 : Rows 48 92 93 := single (bind c_48_92_0.down c_48_92_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_105_0 : PLift (cut 48 105 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_105_1 : PLift (rest 48 105 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_105 : Rows 48 105 106 := single (bind c_48_105_0.down c_48_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_111_0 : PLift (cut 48 111 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_111_1 : PLift (rest 48 111 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_111 : Rows 48 111 112 := single (bind c_48_111_0.down c_48_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_4_0 : PLift (cut 49 4 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_4_1 : PLift (rest 49 4 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_4 : Rows 49 4 5 := single (bind c_49_4_0.down c_49_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_8_0 : PLift (cut 49 8 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_8_1 : PLift (rest 49 8 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_8 : Rows 49 8 9 := single (bind c_49_8_0.down c_49_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_9_0 : PLift (cut 49 9 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_9_1 : PLift (cut 49 9 13 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_9_2 : PLift (rest 49 9 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_9 : Rows 49 9 10 := single (bind c_49_9_0.down (bind c_49_9_1.down c_49_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_30_0 : PLift (cut 49 30 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_30_1 : PLift (cut 49 30 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_30_2 : PLift (cut 49 30 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_30_3 : PLift (cut 49 30 31 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_30_4 : PLift (cut 49 30 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_30_5 : PLift (rest 49 30 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_30 : Rows 49 30 31 := single (bind c_49_30_0.down (bind c_49_30_1.down (bind c_49_30_2.down (bind c_49_30_3.down (bind c_49_30_4.down c_49_30_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_34_0 : PLift (cut 49 34 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_34_1 : PLift (cut 49 34 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_34_2 : PLift (cut 49 34 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_34_3 : PLift (cut 49 34 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_34_4 : PLift (rest 49 34 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_34 : Rows 49 34 35 := single (bind c_49_34_0.down (bind c_49_34_1.down (bind c_49_34_2.down (bind c_49_34_3.down c_49_34_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_53 : PLift (many 49 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_53 : Rows 49 53 54 := block c_49_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_92 : PLift (many 49 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_92 : Rows 49 92 93 := block c_49_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_96_0 : PLift (cut 49 96 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_96_1 : PLift (rest 49 96 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_96 : Rows 49 96 97 := single (bind c_49_96_0.down c_49_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_109_0 : PLift (cut 49 109 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_109_1 : PLift (rest 49 109 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_109 : Rows 49 109 110 := single (bind c_49_109_0.down c_49_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_1_0 : PLift (cut 50 1 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_1_1 : PLift (rest 50 1 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_1 : Rows 50 1 2 := single (bind c_50_1_0.down c_50_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_23_0 : PLift (cut 50 23 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_23_1 : PLift (cut 50 23 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_23_2 : PLift (cut 50 23 18 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_23_3 : PLift (rest 50 23 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_23 : Rows 50 23 24 := single (bind c_50_23_0.down (bind c_50_23_1.down (bind c_50_23_2.down c_50_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_27_0 : PLift (cut 50 27 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_27_1 : PLift (cut 50 27 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_27_2 : PLift (cut 50 27 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_27_3 : PLift (rest 50 27 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_27 : Rows 50 27 28 := single (bind c_50_27_0.down (bind c_50_27_1.down (bind c_50_27_2.down c_50_27_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_31_0 : PLift (cut 50 31 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_31_1 : PLift (cut 50 31 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_31_2 : PLift (rest 50 31 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_31 : Rows 50 31 32 := single (bind c_50_31_0.down (bind c_50_31_1.down c_50_31_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_33_0 : PLift (cut 50 33 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_33_1 : PLift (cut 50 33 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_33_2 : PLift (cut 50 33 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_33_3 : PLift (cut 50 33 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_33_4 : PLift (cut 50 33 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_33_5 : PLift (rest 50 33 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_33 : Rows 50 33 34 := single (bind c_50_33_0.down (bind c_50_33_1.down (bind c_50_33_2.down (bind c_50_33_3.down (bind c_50_33_4.down c_50_33_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_5_0 : PLift (cut 51 5 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_5_1 : PLift (cut 51 5 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_5_2 : PLift (cut 51 5 21 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_5_3 : PLift (rest 51 5 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_5 : Rows 51 5 6 := single (bind c_51_5_0.down (bind c_51_5_1.down (bind c_51_5_2.down c_51_5_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_16_0 : PLift (cut 51 16 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_16_1 : PLift (cut 51 16 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_16_2 : PLift (cut 51 16 15 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_16_3 : PLift (rest 51 16 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_16 : Rows 51 16 17 := single (bind c_51_16_0.down (bind c_51_16_1.down (bind c_51_16_2.down c_51_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_30_0 : PLift (cut 51 30 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_30_1 : PLift (cut 51 30 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_30_2 : PLift (cut 51 30 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_30_3 : PLift (cut 51 30 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_30_4 : PLift (rest 51 30 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_30 : Rows 51 30 31 := single (bind c_51_30_0.down (bind c_51_30_1.down (bind c_51_30_2.down (bind c_51_30_3.down c_51_30_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_37 : PLift (many 51 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_37 : Rows 51 37 38 := block c_51_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_111_0 : PLift (cut 51 111 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_111_1 : PLift (rest 51 111 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_111 : Rows 51 111 112 := single (bind c_51_111_0.down c_51_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_10 : PLift (many 52 10 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_10 : Rows 52 10 12 := block c_52_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_0 : PLift (cut 52 18 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_1 : PLift (cut 52 18 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_2 : PLift (cut 52 18 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_3 : PLift (cut 52 18 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_4 : PLift (cut 52 18 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_5 : PLift (cut 52 18 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_6 : PLift (cut 52 18 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_7 : PLift (cut 52 18 30 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_18_8 : PLift (rest 52 18 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_18 : Rows 52 18 19 := single (bind c_52_18_0.down (bind c_52_18_1.down (bind c_52_18_2.down (bind c_52_18_3.down (bind c_52_18_4.down (bind c_52_18_5.down (bind c_52_18_6.down (bind c_52_18_7.down c_52_18_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_27_0 : PLift (cut 52 27 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_27_1 : PLift (cut 52 27 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_27_2 : PLift (cut 52 27 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_27_3 : PLift (cut 52 27 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_27_4 : PLift (cut 52 27 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_27_5 : PLift (cut 52 27 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_27_6 : PLift (rest 52 27 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_27 : Rows 52 27 28 := single (bind c_52_27_0.down (bind c_52_27_1.down (bind c_52_27_2.down (bind c_52_27_3.down (bind c_52_27_4.down (bind c_52_27_5.down c_52_27_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_33_0 : PLift (cut 52 33 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_33_1 : PLift (cut 52 33 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_33_2 : PLift (cut 52 33 16 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_33_3 : PLift (cut 52 33 28 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_33_4 : PLift (cut 52 33 41 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_33_5 : PLift (rest 52 33 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_33 : Rows 52 33 34 := single (bind c_52_33_0.down (bind c_52_33_1.down (bind c_52_33_2.down (bind c_52_33_3.down (bind c_52_33_4.down c_52_33_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_38 : PLift (many 52 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_38 : Rows 52 38 39 := block c_52_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_67_0 : PLift (cut 52 67 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_67_1 : PLift (rest 52 67 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_67 : Rows 52 67 68 := single (bind c_52_67_0.down c_52_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_70_0 : PLift (cut 52 70 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_70_1 : PLift (rest 52 70 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_70 : Rows 52 70 71 := single (bind c_52_70_0.down c_52_70_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_87 : PLift (many 52 87 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_87 : Rows 52 87 90 := block c_52_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_97_0 : PLift (cut 52 97 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_97_1 : PLift (rest 52 97 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_97 : Rows 52 97 98 := single (bind c_52_97_0.down c_52_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_101 : PLift (many 52 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_101 : Rows 52 101 102 := block c_52_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_102_0 : PLift (cut 52 102 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_102_1 : PLift (cut 52 102 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_102_2 : PLift (cut 52 102 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_102_3 : PLift (rest 52 102 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_102 : Rows 52 102 103 := single (bind c_52_102_0.down (bind c_52_102_1.down (bind c_52_102_2.down c_52_102_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_104 : PLift (many 52 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_104 : Rows 52 104 105 := block c_52_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_0 : PLift (cut 53 9 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_1 : PLift (cut 53 9 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_2 : PLift (cut 53 9 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_3 : PLift (cut 53 9 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_4 : PLift (cut 53 9 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_5 : PLift (cut 53 9 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_6 : PLift (cut 53 9 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_9_7 : PLift (rest 53 9 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_9 : Rows 53 9 10 := single (bind c_53_9_0.down (bind c_53_9_1.down (bind c_53_9_2.down (bind c_53_9_3.down (bind c_53_9_4.down (bind c_53_9_5.down (bind c_53_9_6.down c_53_9_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_0 : PLift (cut 53 13 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_1 : PLift (cut 53 13 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_2 : PLift (cut 53 13 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_3 : PLift (cut 53 13 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_4 : PLift (cut 53 13 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_5 : PLift (cut 53 13 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_6 : PLift (cut 53 13 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_7 : PLift (cut 53 13 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_8 : PLift (cut 53 13 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_13_9 : PLift (rest 53 13 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_13 : Rows 53 13 14 := single (bind c_53_13_0.down (bind c_53_13_1.down (bind c_53_13_2.down (bind c_53_13_3.down (bind c_53_13_4.down (bind c_53_13_5.down (bind c_53_13_6.down (bind c_53_13_7.down (bind c_53_13_8.down c_53_13_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_14_0 : PLift (cut 53 14 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_14_1 : PLift (rest 53 14 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_14 : Rows 53 14 15 := single (bind c_53_14_0.down c_53_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_34_0 : PLift (cut 53 34 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_34_1 : PLift (cut 53 34 5 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_34_2 : PLift (rest 53 34 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_34 : Rows 53 34 35 := single (bind c_53_34_0.down (bind c_53_34_1.down c_53_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_0_0 : PLift (cut 54 0 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_0_1 : PLift (rest 54 0 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_0 : Rows 54 0 1 := single (bind c_54_0_0.down c_54_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_4_0 : PLift (cut 54 4 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_4_1 : PLift (cut 54 4 29 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_4_2 : PLift (rest 54 4 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_4 : Rows 54 4 5 := single (bind c_54_4_0.down (bind c_54_4_1.down c_54_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_19_0 : PLift (cut 54 19 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_19_1 : PLift (cut 54 19 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_19_2 : PLift (cut 54 19 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_19_3 : PLift (cut 54 19 25 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_19_4 : PLift (rest 54 19 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_19 : Rows 54 19 20 := single (bind c_54_19_0.down (bind c_54_19_1.down (bind c_54_19_2.down (bind c_54_19_3.down c_54_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_41 : PLift (many 54 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_41 : Rows 54 41 42 := block c_54_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_52_0 : PLift (cut 54 52 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_52_1 : PLift (rest 54 52 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_52 : Rows 54 52 53 := single (bind c_54_52_0.down c_54_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_55_0 : PLift (cut 54 55 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_55_1 : PLift (rest 54 55 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_55 : Rows 54 55 56 := single (bind c_54_55_0.down c_54_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_59_0 : PLift (cut 54 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_59_1 : PLift (cut 54 59 4 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_59_2 : PLift (cut 54 59 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_59_3 : PLift (rest 54 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_59 : Rows 54 59 60 := single (bind c_54_59_0.down (bind c_54_59_1.down (bind c_54_59_2.down c_54_59_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_69 : PLift (many 54 69 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_69 : Rows 54 69 70 := block c_54_69.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_78 : PLift (many 54 78 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_78 : Rows 54 78 79 := block c_54_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_92 : PLift (many 54 92 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_92 : Rows 54 92 95 := block c_54_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_99 : PLift (many 54 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_99 : Rows 54 99 100 := block c_54_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_108 : PLift (many 54 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_108 : Rows 54 108 109 := block c_54_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_22_0 : PLift (cut 55 22 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_22_1 : PLift (cut 55 22 24 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_22_2 : PLift (rest 55 22 51 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_22 : Rows 55 22 23 := single (bind c_55_22_0.down (bind c_55_22_1.down c_55_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_0 : PLift (cut 55 30 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_1 : PLift (cut 55 30 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_2 : PLift (cut 55 30 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_3 : PLift (cut 55 30 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_4 : PLift (cut 55 30 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_5 : PLift (cut 55 30 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_6 : PLift (cut 55 30 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_7 : PLift (cut 55 30 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_8 : PLift (cut 55 30 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_9 : PLift (cut 55 30 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_10 : PLift (cut 55 30 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_11 : PLift (cut 55 30 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_12 : PLift (cut 55 30 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_13 : PLift (cut 55 30 44 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_14 : PLift (cut 55 30 45 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_30_15 : PLift (rest 55 30 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_30 : Rows 55 30 31 := single (bind c_55_30_0.down (bind c_55_30_1.down (bind c_55_30_2.down (bind c_55_30_3.down (bind c_55_30_4.down (bind c_55_30_5.down (bind c_55_30_6.down (bind c_55_30_7.down (bind c_55_30_8.down (bind c_55_30_9.down (bind c_55_30_10.down (bind c_55_30_11.down (bind c_55_30_12.down (bind c_55_30_13.down (bind c_55_30_14.down c_55_30_15.down)))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_44_0 : PLift (cut 55 44 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_44_1 : PLift (cut 55 44 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_44_2 : PLift (rest 55 44 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_44 : Rows 55 44 45 := single (bind c_55_44_0.down (bind c_55_44_1.down c_55_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_69_0 : PLift (cut 55 69 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_69_1 : PLift (cut 55 69 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_69_2 : PLift (rest 55 69 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_69 : Rows 55 69 70 := single (bind c_55_69_0.down (bind c_55_69_1.down c_55_69_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_8_0 : PLift (cut 56 8 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_8_1 : PLift (rest 56 8 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_8 : Rows 56 8 9 := single (bind c_56_8_0.down c_56_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_10 : PLift (many 56 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_10 : Rows 56 10 11 := block c_56_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_0 : PLift (cut 56 29 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_1 : PLift (cut 56 29 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_2 : PLift (cut 56 29 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_3 : PLift (cut 56 29 16 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_4 : PLift (cut 56 29 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_5 : PLift (cut 56 29 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_6 : PLift (cut 56 29 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_7 : PLift (cut 56 29 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_8 : PLift (cut 56 29 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_9 : PLift (cut 56 29 32 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_10 : PLift (cut 56 29 35 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_11 : PLift (cut 56 29 40 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_29_12 : PLift (rest 56 29 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_29 : Rows 56 29 30 := single (bind c_56_29_0.down (bind c_56_29_1.down (bind c_56_29_2.down (bind c_56_29_3.down (bind c_56_29_4.down (bind c_56_29_5.down (bind c_56_29_6.down (bind c_56_29_7.down (bind c_56_29_8.down (bind c_56_29_9.down (bind c_56_29_10.down (bind c_56_29_11.down c_56_29_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_43_0 : PLift (cut 56 43 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_43_1 : PLift (cut 56 43 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_43_2 : PLift (rest 56 43 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_43 : Rows 56 43 44 := single (bind c_56_43_0.down (bind c_56_43_1.down c_56_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_0 : PLift (cut 56 48 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_1 : PLift (cut 56 48 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_2 : PLift (cut 56 48 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_3 : PLift (cut 56 48 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_4 : PLift (cut 56 48 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_5 : PLift (cut 56 48 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_6 : PLift (cut 56 48 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_7 : PLift (cut 56 48 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_48_8 : PLift (rest 56 48 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_48 : Rows 56 48 49 := single (bind c_56_48_0.down (bind c_56_48_1.down (bind c_56_48_2.down (bind c_56_48_3.down (bind c_56_48_4.down (bind c_56_48_5.down (bind c_56_48_6.down (bind c_56_48_7.down c_56_48_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_0 : PLift (cut 56 59 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_1 : PLift (cut 56 59 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_2 : PLift (cut 56 59 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_3 : PLift (cut 56 59 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_4 : PLift (cut 56 59 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_5 : PLift (cut 56 59 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_6 : PLift (cut 56 59 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_7 : PLift (cut 56 59 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_8 : PLift (cut 56 59 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_9 : PLift (cut 56 59 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_59_10 : PLift (rest 56 59 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_59 : Rows 56 59 60 := single (bind c_56_59_0.down (bind c_56_59_1.down (bind c_56_59_2.down (bind c_56_59_3.down (bind c_56_59_4.down (bind c_56_59_5.down (bind c_56_59_6.down (bind c_56_59_7.down (bind c_56_59_8.down (bind c_56_59_9.down c_56_59_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_95_0 : PLift (cut 56 95 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_95_1 : PLift (cut 56 95 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_95_2 : PLift (rest 56 95 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_95 : Rows 56 95 96 := single (bind c_56_95_0.down (bind c_56_95_1.down c_56_95_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_101_0 : PLift (cut 56 101 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_101_1 : PLift (cut 56 101 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_101_2 : PLift (cut 56 101 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_101_3 : PLift (rest 56 101 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_101 : Rows 56 101 102 := single (bind c_56_101_0.down (bind c_56_101_1.down (bind c_56_101_2.down c_56_101_3.down)))

end KThree.SupportBatch3
