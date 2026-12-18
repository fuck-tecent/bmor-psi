import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_5_0 : PLift (cut 57 5 0 40 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_5_1 : PLift (rest 57 5 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_5 : Rows 57 5 6 := single (bind c_57_5_0.down c_57_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_27_0 : PLift (cut 57 27 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_27_1 : PLift (cut 57 27 15 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_27_2 : PLift (cut 57 27 28 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_27_3 : PLift (cut 57 27 44 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_27_4 : PLift (rest 57 27 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_27 : Rows 57 27 28 := single (bind c_57_27_0.down (bind c_57_27_1.down (bind c_57_27_2.down (bind c_57_27_3.down c_57_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_33_0 : PLift (cut 57 33 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_33_1 : PLift (cut 57 33 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_33_2 : PLift (cut 57 33 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_33_3 : PLift (cut 57 33 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_33_4 : PLift (cut 57 33 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_33_5 : PLift (cut 57 33 34 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_33_6 : PLift (rest 57 33 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_33 : Rows 57 33 34 := single (bind c_57_33_0.down (bind c_57_33_1.down (bind c_57_33_2.down (bind c_57_33_3.down (bind c_57_33_4.down (bind c_57_33_5.down c_57_33_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_46_0 : PLift (cut 57 46 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_46_1 : PLift (rest 57 46 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_46 : Rows 57 46 47 := single (bind c_57_46_0.down c_57_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_53 : PLift (many 57 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_53 : Rows 57 53 54 := block c_57_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_87 : PLift (many 57 87 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_87 : Rows 57 87 88 := block c_57_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_98_0 : PLift (cut 57 98 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_98_1 : PLift (rest 57 98 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_98 : Rows 57 98 99 := single (bind c_57_98_0.down c_57_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_99 : PLift (many 57 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_99 : Rows 57 99 100 := block c_57_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_17_0 : PLift (cut 58 17 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_17_1 : PLift (cut 58 17 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_17_2 : PLift (cut 58 17 23 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_17_3 : PLift (cut 58 17 37 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_17_4 : PLift (cut 58 17 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_17_5 : PLift (rest 58 17 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_17 : Rows 58 17 18 := single (bind c_58_17_0.down (bind c_58_17_1.down (bind c_58_17_2.down (bind c_58_17_3.down (bind c_58_17_4.down c_58_17_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_43_0 : PLift (cut 58 43 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_43_1 : PLift (cut 58 43 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_43_2 : PLift (cut 58 43 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_43_3 : PLift (rest 58 43 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_43 : Rows 58 43 44 := single (bind c_58_43_0.down (bind c_58_43_1.down (bind c_58_43_2.down c_58_43_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_45_0 : PLift (cut 58 45 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_45_1 : PLift (cut 58 45 6 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_45_2 : PLift (rest 58 45 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_45 : Rows 58 45 46 := single (bind c_58_45_0.down (bind c_58_45_1.down c_58_45_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_0 : PLift (cut 58 62 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_1 : PLift (cut 58 62 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_2 : PLift (cut 58 62 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_3 : PLift (cut 58 62 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_4 : PLift (cut 58 62 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_5 : PLift (cut 58 62 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_6 : PLift (cut 58 62 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_62_7 : PLift (rest 58 62 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_62 : Rows 58 62 63 := single (bind c_58_62_0.down (bind c_58_62_1.down (bind c_58_62_2.down (bind c_58_62_3.down (bind c_58_62_4.down (bind c_58_62_5.down (bind c_58_62_6.down c_58_62_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_105_0 : PLift (cut 58 105 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_105_1 : PLift (rest 58 105 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_105 : Rows 58 105 106 := single (bind c_58_105_0.down c_58_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_119 : PLift (many 58 119 35 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_119 : Rows 58 119 154 := block c_58_119.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_3_0 : PLift (cut 59 3 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_3_1 : PLift (cut 59 3 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_3_2 : PLift (cut 59 3 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_3_3 : PLift (cut 59 3 14 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_3_4 : PLift (rest 59 3 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_3 : Rows 59 3 4 := single (bind c_59_3_0.down (bind c_59_3_1.down (bind c_59_3_2.down (bind c_59_3_3.down c_59_3_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_10_0 : PLift (cut 59 10 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_10_1 : PLift (cut 59 10 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_10_2 : PLift (rest 59 10 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_10 : Rows 59 10 11 := single (bind c_59_10_0.down (bind c_59_10_1.down c_59_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_48_0 : PLift (cut 59 48 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_48_1 : PLift (cut 59 48 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_48_2 : PLift (cut 59 48 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_48_3 : PLift (rest 59 48 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_48 : Rows 59 48 49 := single (bind c_59_48_0.down (bind c_59_48_1.down (bind c_59_48_2.down c_59_48_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_51_0 : PLift (cut 59 51 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_51_1 : PLift (rest 59 51 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_51 : Rows 59 51 52 := single (bind c_59_51_0.down c_59_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_59_0 : PLift (cut 59 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_59_1 : PLift (rest 59 59 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_59 : Rows 59 59 60 := single (bind c_59_59_0.down c_59_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_64_0 : PLift (cut 59 64 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_64_1 : PLift (cut 59 64 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_64_2 : PLift (rest 59 64 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_64 : Rows 59 64 65 := single (bind c_59_64_0.down (bind c_59_64_1.down c_59_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_1 : PLift (many 60 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_1 : Rows 60 1 2 := block c_60_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_10_0 : PLift (cut 60 10 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_10_1 : PLift (cut 60 10 11 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_10_2 : PLift (rest 60 10 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_10 : Rows 60 10 11 := single (bind c_60_10_0.down (bind c_60_10_1.down c_60_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_21_0 : PLift (cut 60 21 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_21_1 : PLift (rest 60 21 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_21 : Rows 60 21 22 := single (bind c_60_21_0.down c_60_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_35_0 : PLift (cut 60 35 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_35_1 : PLift (cut 60 35 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_35_2 : PLift (cut 60 35 25 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_35_3 : PLift (cut 60 35 38 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_35_4 : PLift (rest 60 35 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_35 : Rows 60 35 36 := single (bind c_60_35_0.down (bind c_60_35_1.down (bind c_60_35_2.down (bind c_60_35_3.down c_60_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_58_0 : PLift (cut 60 58 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_58_1 : PLift (cut 60 58 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_58_2 : PLift (cut 60 58 20 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_58_3 : PLift (rest 60 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_58 : Rows 60 58 59 := single (bind c_60_58_0.down (bind c_60_58_1.down (bind c_60_58_2.down c_60_58_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_70_0 : PLift (cut 60 70 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_70_1 : PLift (cut 60 70 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_70_2 : PLift (rest 60 70 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_70 : Rows 60 70 71 := single (bind c_60_70_0.down (bind c_60_70_1.down c_60_70_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_80 : PLift (many 60 80 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_80 : Rows 60 80 82 := block c_60_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_98_0 : PLift (cut 60 98 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_98_1 : PLift (rest 60 98 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_98 : Rows 60 98 99 := single (bind c_60_98_0.down c_60_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_99_0 : PLift (cut 60 99 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_99_1 : PLift (rest 60 99 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_99 : Rows 60 99 100 := single (bind c_60_99_0.down c_60_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_101 : PLift (many 60 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_101 : Rows 60 101 102 := block c_60_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_112 : PLift (many 60 112 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_112 : Rows 60 112 113 := block c_60_112.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_0 : PLift (cut 61 17 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_1 : PLift (cut 61 17 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_2 : PLift (cut 61 17 11 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_3 : PLift (cut 61 17 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_4 : PLift (cut 61 17 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_5 : PLift (cut 61 17 34 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_6 : PLift (cut 61 17 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_17_7 : PLift (rest 61 17 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_17 : Rows 61 17 18 := single (bind c_61_17_0.down (bind c_61_17_1.down (bind c_61_17_2.down (bind c_61_17_3.down (bind c_61_17_4.down (bind c_61_17_5.down (bind c_61_17_6.down c_61_17_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_32_0 : PLift (cut 61 32 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_32_1 : PLift (cut 61 32 26 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_32_2 : PLift (cut 61 32 43 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_32_3 : PLift (rest 61 32 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_32 : Rows 61 32 33 := single (bind c_61_32_0.down (bind c_61_32_1.down (bind c_61_32_2.down c_61_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_58_0 : PLift (cut 61 58 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_58_1 : PLift (rest 61 58 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_58 : Rows 61 58 59 := single (bind c_61_58_0.down c_61_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_72_0 : PLift (cut 61 72 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_72_1 : PLift (rest 61 72 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_72 : Rows 61 72 73 := single (bind c_61_72_0.down c_61_72_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_73_0 : PLift (cut 61 73 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_73_1 : PLift (cut 61 73 9 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_73_2 : PLift (rest 61 73 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_73 : Rows 61 73 74 := single (bind c_61_73_0.down (bind c_61_73_1.down c_61_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_110_0 : PLift (cut 61 110 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_110_1 : PLift (cut 61 110 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_110_2 : PLift (cut 61 110 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_110_3 : PLift (rest 61 110 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_110 : Rows 61 110 111 := single (bind c_61_110_0.down (bind c_61_110_1.down (bind c_61_110_2.down c_61_110_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_15_0 : PLift (cut 62 15 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_15_1 : PLift (cut 62 15 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_15_2 : PLift (cut 62 15 18 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_15_3 : PLift (rest 62 15 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_15 : Rows 62 15 16 := single (bind c_62_15_0.down (bind c_62_15_1.down (bind c_62_15_2.down c_62_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_18 : PLift (many 62 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_18 : Rows 62 18 19 := block c_62_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_22_0 : PLift (cut 62 22 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_22_1 : PLift (cut 62 22 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_22_2 : PLift (rest 62 22 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_22 : Rows 62 22 23 := single (bind c_62_22_0.down (bind c_62_22_1.down c_62_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_26_0 : PLift (cut 62 26 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_26_1 : PLift (cut 62 26 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_26_2 : PLift (rest 62 26 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_26 : Rows 62 26 27 := single (bind c_62_26_0.down (bind c_62_26_1.down c_62_26_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_45_0 : PLift (cut 62 45 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_45_1 : PLift (cut 62 45 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_45_2 : PLift (cut 62 45 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_45_3 : PLift (rest 62 45 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_45 : Rows 62 45 46 := single (bind c_62_45_0.down (bind c_62_45_1.down (bind c_62_45_2.down c_62_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_47_0 : PLift (cut 62 47 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_47_1 : PLift (rest 62 47 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_47 : Rows 62 47 48 := single (bind c_62_47_0.down c_62_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_68 : PLift (many 62 68 76 = true) := ⟨batched (by decide +kernel)⟩
theorem r_62_68 : Rows 62 68 144 := block c_62_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_6 : PLift (many 63 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_6 : Rows 63 6 7 := block c_63_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_9 : PLift (many 63 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_9 : Rows 63 9 10 := block c_63_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_11_0 : PLift (cut 63 11 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_11_1 : PLift (cut 63 11 21 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_11_2 : PLift (rest 63 11 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_11 : Rows 63 11 12 := single (bind c_63_11_0.down (bind c_63_11_1.down c_63_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_40_0 : PLift (cut 63 40 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_40_1 : PLift (rest 63 40 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_40 : Rows 63 40 41 := single (bind c_63_40_0.down c_63_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_91 : PLift (many 63 91 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_91 : Rows 63 91 92 := block c_63_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_98_0 : PLift (cut 63 98 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_98_1 : PLift (rest 63 98 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_98 : Rows 63 98 99 := single (bind c_63_98_0.down c_63_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_8_0 : PLift (cut 64 8 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_8_1 : PLift (cut 64 8 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_8_2 : PLift (cut 64 8 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_8_3 : PLift (cut 64 8 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_8_4 : PLift (cut 64 8 35 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_8_5 : PLift (rest 64 8 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_8 : Rows 64 8 9 := single (bind c_64_8_0.down (bind c_64_8_1.down (bind c_64_8_2.down (bind c_64_8_3.down (bind c_64_8_4.down c_64_8_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_11_0 : PLift (cut 64 11 0 35 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_11_1 : PLift (rest 64 11 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_11 : Rows 64 11 12 := single (bind c_64_11_0.down c_64_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_23_0 : PLift (cut 64 23 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_23_1 : PLift (cut 64 23 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_23_2 : PLift (cut 64 23 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_23_3 : PLift (cut 64 23 23 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_23_4 : PLift (cut 64 23 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_23_5 : PLift (rest 64 23 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_23 : Rows 64 23 24 := single (bind c_64_23_0.down (bind c_64_23_1.down (bind c_64_23_2.down (bind c_64_23_3.down (bind c_64_23_4.down c_64_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_43_0 : PLift (cut 64 43 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_43_1 : PLift (rest 64 43 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_43 : Rows 64 43 44 := single (bind c_64_43_0.down c_64_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_45_0 : PLift (cut 64 45 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_45_1 : PLift (cut 64 45 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_45_2 : PLift (cut 64 45 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_45_3 : PLift (rest 64 45 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_45 : Rows 64 45 46 := single (bind c_64_45_0.down (bind c_64_45_1.down (bind c_64_45_2.down c_64_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_64 : PLift (many 64 64 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_64 : Rows 64 64 65 := block c_64_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_73 : PLift (many 64 73 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_73 : Rows 64 73 74 := block c_64_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_86_0 : PLift (cut 64 86 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_86_1 : PLift (cut 64 86 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_86_2 : PLift (rest 64 86 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_86 : Rows 64 86 87 := single (bind c_64_86_0.down (bind c_64_86_1.down c_64_86_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_110_0 : PLift (cut 64 110 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_110_1 : PLift (rest 64 110 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_110 : Rows 64 110 111 := single (bind c_64_110_0.down c_64_110_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_112_0 : PLift (cut 64 112 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_112_1 : PLift (cut 64 112 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_112_2 : PLift (cut 64 112 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_112_3 : PLift (rest 64 112 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_112 : Rows 64 112 113 := single (bind c_64_112_0.down (bind c_64_112_1.down (bind c_64_112_2.down c_64_112_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_7_0 : PLift (cut 65 7 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_7_1 : PLift (cut 65 7 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_7_2 : PLift (rest 65 7 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_7 : Rows 65 7 8 := single (bind c_65_7_0.down (bind c_65_7_1.down c_65_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_14_0 : PLift (cut 65 14 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_14_1 : PLift (rest 65 14 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_14 : Rows 65 14 15 := single (bind c_65_14_0.down c_65_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_48 : PLift (many 65 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_48 : Rows 65 48 49 := block c_65_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_61_0 : PLift (cut 65 61 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_61_1 : PLift (rest 65 61 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_61 : Rows 65 61 62 := single (bind c_65_61_0.down c_65_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_84 : PLift (many 65 84 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_84 : Rows 65 84 85 := block c_65_84.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_102 : PLift (many 65 102 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_102 : Rows 65 102 103 := block c_65_102.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_103_0 : PLift (cut 65 103 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_103_1 : PLift (rest 65 103 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_103 : Rows 65 103 104 := single (bind c_65_103_0.down c_65_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_6 : PLift (many 66 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_6 : Rows 66 6 7 := block c_66_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_9_0 : PLift (cut 66 9 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_9_1 : PLift (cut 66 9 3 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_9_2 : PLift (cut 66 9 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_9_3 : PLift (rest 66 9 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_9 : Rows 66 9 10 := single (bind c_66_9_0.down (bind c_66_9_1.down (bind c_66_9_2.down c_66_9_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_19_0 : PLift (cut 66 19 0 41 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_19_1 : PLift (rest 66 19 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_19 : Rows 66 19 20 := single (bind c_66_19_0.down c_66_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_63_0 : PLift (cut 66 63 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_63_1 : PLift (cut 66 63 11 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_63_2 : PLift (rest 66 63 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_63 : Rows 66 63 64 := single (bind c_66_63_0.down (bind c_66_63_1.down c_66_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_64_0 : PLift (cut 66 64 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_64_1 : PLift (rest 66 64 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_64 : Rows 66 64 65 := single (bind c_66_64_0.down c_66_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_107 : PLift (many 66 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_107 : Rows 66 107 108 := block c_66_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_2_0 : PLift (cut 67 2 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_2_1 : PLift (cut 67 2 13 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_2_2 : PLift (rest 67 2 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_2 : Rows 67 2 3 := single (bind c_67_2_0.down (bind c_67_2_1.down c_67_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_4_0 : PLift (cut 67 4 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_4_1 : PLift (cut 67 4 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_4_2 : PLift (rest 67 4 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_4 : Rows 67 4 5 := single (bind c_67_4_0.down (bind c_67_4_1.down c_67_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_34_0 : PLift (cut 67 34 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_34_1 : PLift (cut 67 34 14 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_34_2 : PLift (rest 67 34 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_34 : Rows 67 34 35 := single (bind c_67_34_0.down (bind c_67_34_1.down c_67_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_0 : PLift (cut 67 68 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_1 : PLift (cut 67 68 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_2 : PLift (cut 67 68 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_3 : PLift (cut 67 68 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_4 : PLift (cut 67 68 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_5 : PLift (cut 67 68 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_6 : PLift (cut 67 68 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_68_7 : PLift (rest 67 68 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_68 : Rows 67 68 69 := single (bind c_67_68_0.down (bind c_67_68_1.down (bind c_67_68_2.down (bind c_67_68_3.down (bind c_67_68_4.down (bind c_67_68_5.down (bind c_67_68_6.down c_67_68_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_70_0 : PLift (cut 67 70 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_70_1 : PLift (cut 67 70 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_70_2 : PLift (cut 67 70 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_70_3 : PLift (cut 67 70 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_70_4 : PLift (rest 67 70 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_70 : Rows 67 70 71 := single (bind c_67_70_0.down (bind c_67_70_1.down (bind c_67_70_2.down (bind c_67_70_3.down c_67_70_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_76_0 : PLift (cut 67 76 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_76_1 : PLift (cut 67 76 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_76_2 : PLift (rest 67 76 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_76 : Rows 67 76 77 := single (bind c_67_76_0.down (bind c_67_76_1.down c_67_76_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_77 : PLift (many 67 77 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_77 : Rows 67 77 81 := block c_67_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_84_0 : PLift (cut 67 84 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_84_1 : PLift (cut 67 84 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_84_2 : PLift (rest 67 84 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_84 : Rows 67 84 85 := single (bind c_67_84_0.down (bind c_67_84_1.down c_67_84_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_85_0 : PLift (cut 67 85 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_85_1 : PLift (rest 67 85 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_85 : Rows 67 85 86 := single (bind c_67_85_0.down c_67_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_97 : PLift (many 67 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_97 : Rows 67 97 98 := block c_67_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_6_0 : PLift (cut 68 6 0 34 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_6_1 : PLift (rest 68 6 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_6 : Rows 68 6 7 := single (bind c_68_6_0.down c_68_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_15_0 : PLift (cut 68 15 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_15_1 : PLift (cut 68 15 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_15_2 : PLift (cut 68 15 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_15_3 : PLift (cut 68 15 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_15_4 : PLift (rest 68 15 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_15 : Rows 68 15 16 := single (bind c_68_15_0.down (bind c_68_15_1.down (bind c_68_15_2.down (bind c_68_15_3.down c_68_15_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_32_0 : PLift (cut 68 32 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_32_1 : PLift (cut 68 32 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_32_2 : PLift (cut 68 32 32 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_32_3 : PLift (rest 68 32 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_32 : Rows 68 32 33 := single (bind c_68_32_0.down (bind c_68_32_1.down (bind c_68_32_2.down c_68_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_54_0 : PLift (cut 68 54 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_54_1 : PLift (rest 68 54 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_54 : Rows 68 54 55 := single (bind c_68_54_0.down c_68_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_66_0 : PLift (cut 68 66 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_66_1 : PLift (cut 68 66 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_66_2 : PLift (cut 68 66 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_66_3 : PLift (cut 68 66 20 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_66_4 : PLift (cut 68 66 32 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_66_5 : PLift (rest 68 66 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_66 : Rows 68 66 67 := single (bind c_68_66_0.down (bind c_68_66_1.down (bind c_68_66_2.down (bind c_68_66_3.down (bind c_68_66_4.down c_68_66_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_74 : PLift (many 68 74 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_74 : Rows 68 74 76 := block c_68_74.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_109 : PLift (many 68 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_109 : Rows 68 109 110 := block c_68_109.down

end KThree.SupportBatch3
