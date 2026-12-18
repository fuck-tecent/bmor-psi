import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_5_7_0 : PLift (rest 5 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_5_7_0 : rest 5 7 0 = true := vizMemCalc_run_5_7_0.down
theorem row_5_7 : Rows 5 7 8 := single run_5_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_14_3_0 : PLift (cut 14 3 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_14_3_0 : cut 14 3 0 7 = true := vizMemCalc_run_14_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_14_3_1 : PLift (rest 14 3 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_14_3_1 : rest 14 3 7 = true := vizMemCalc_run_14_3_1.down
theorem row_14_3 : Rows 14 3 4 := single (bind run_14_3_0 run_14_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_0 : PLift (many 17 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_17_0 : many 17 0 4 = true := vizMemCalc_run_17_0.down
theorem row_17_0 : Rows 17 0 4 := block run_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_8 : PLift (many 17 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_17_8 : many 17 8 2 = true := vizMemCalc_run_17_8.down
theorem row_17_8 : Rows 17 8 10 := block run_17_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_0 : PLift (many 21 0 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_21_0 : many 21 0 6 = true := vizMemCalc_run_21_0.down
theorem row_21_0 : Rows 21 0 6 := block run_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_40_0 : PLift (cut 27 40 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_40_0 : cut 27 40 0 18 = true := vizMemCalc_run_27_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_40_1 : PLift (cut 27 40 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_40_1 : cut 27 40 18 8 = true := vizMemCalc_run_27_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_40_2 : PLift (rest 27 40 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_40_2 : rest 27 40 26 = true := vizMemCalc_run_27_40_2.down
theorem row_27_40 : Rows 27 40 41 := single (bind run_27_40_0 (bind run_27_40_1 run_27_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_2_0 : PLift (rest 46 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_2_0 : rest 46 2 0 = true := vizMemCalc_run_46_2_0.down
theorem row_46_2 : Rows 46 2 3 := single run_46_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_40_0 : PLift (rest 46 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_40_0 : rest 46 40 0 = true := vizMemCalc_run_46_40_0.down
theorem row_46_40 : Rows 46 40 41 := single run_46_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_56_0 : PLift (cut 46 56 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_56_0 : cut 46 56 0 19 = true := vizMemCalc_run_46_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_56_1 : PLift (cut 46 56 19 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_56_1 : cut 46 56 19 14 = true := vizMemCalc_run_46_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_56_2 : PLift (rest 46 56 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_56_2 : rest 46 56 33 = true := vizMemCalc_run_46_56_2.down
theorem row_46_56 : Rows 46 56 57 := single (bind run_46_56_0 (bind run_46_56_1 run_46_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_102_0 : PLift (rest 46 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_102_0 : rest 46 102 0 = true := vizMemCalc_run_46_102_0.down
theorem row_46_102 : Rows 46 102 103 := single run_46_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_17_0 : PLift (cut 48 17 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_17_0 : cut 48 17 0 17 = true := vizMemCalc_run_48_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_17_1 : PLift (rest 48 17 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_17_1 : rest 48 17 17 = true := vizMemCalc_run_48_17_1.down
theorem row_48_17 : Rows 48 17 18 := single (bind run_48_17_0 run_48_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_68_0 : PLift (cut 48 68 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_68_0 : cut 48 68 0 4 = true := vizMemCalc_run_48_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_68_1 : PLift (rest 48 68 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_68_1 : rest 48 68 4 = true := vizMemCalc_run_48_68_1.down
theorem row_48_68 : Rows 48 68 69 := single (bind run_48_68_0 run_48_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_108_0 : PLift (rest 48 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_108_0 : rest 48 108 0 = true := vizMemCalc_run_48_108_0.down
theorem row_48_108 : Rows 48 108 109 := single run_48_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_0 : PLift (cut 49 56 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_56_0 : cut 49 56 0 10 = true := vizMemCalc_run_49_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_1 : PLift (cut 49 56 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_56_1 : cut 49 56 10 3 = true := vizMemCalc_run_49_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_2 : PLift (cut 49 56 13 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_56_2 : cut 49 56 13 3 = true := vizMemCalc_run_49_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_3 : PLift (cut 49 56 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_56_3 : cut 49 56 16 1 = true := vizMemCalc_run_49_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_4 : PLift (cut 49 56 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_56_4 : cut 49 56 17 1 = true := vizMemCalc_run_49_56_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_5 : PLift (cut 49 56 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_56_5 : cut 49 56 18 5 = true := vizMemCalc_run_49_56_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_6 : PLift (cut 49 56 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_56_6 : cut 49 56 23 11 = true := vizMemCalc_run_49_56_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_56_7 : PLift (rest 49 56 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_56_7 : rest 49 56 34 = true := vizMemCalc_run_49_56_7.down
theorem row_49_56 : Rows 49 56 57 := single (bind run_49_56_0 (bind run_49_56_1 (bind run_49_56_2 (bind run_49_56_3 (bind run_49_56_4 (bind run_49_56_5 (bind run_49_56_6 run_49_56_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_111_0 : PLift (rest 50 111 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_111_0 : rest 50 111 0 = true := vizMemCalc_run_50_111_0.down
theorem row_50_111 : Rows 50 111 112 := single run_50_111_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_119_0 : PLift (rest 50 119 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_119_0 : rest 50 119 0 = true := vizMemCalc_run_50_119_0.down
theorem row_50_119 : Rows 50 119 120 := single run_50_119_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_35_0 : PLift (cut 51 35 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_35_0 : cut 51 35 0 9 = true := vizMemCalc_run_51_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_35_1 : PLift (cut 51 35 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_35_1 : cut 51 35 9 10 = true := vizMemCalc_run_51_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_35_2 : PLift (cut 51 35 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_35_2 : cut 51 35 19 6 = true := vizMemCalc_run_51_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_35_3 : PLift (cut 51 35 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_35_3 : cut 51 35 25 1 = true := vizMemCalc_run_51_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_35_4 : PLift (cut 51 35 26 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_35_4 : cut 51 35 26 1 = true := vizMemCalc_run_51_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_35_5 : PLift (rest 51 35 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_35_5 : rest 51 35 27 = true := vizMemCalc_run_51_35_5.down
theorem row_51_35 : Rows 51 35 36 := single (bind run_51_35_0 (bind run_51_35_1 (bind run_51_35_2 (bind run_51_35_3 (bind run_51_35_4 run_51_35_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_57_0 : PLift (cut 51 57 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_57_0 : cut 51 57 0 22 = true := vizMemCalc_run_51_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_57_1 : PLift (cut 51 57 22 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_57_1 : cut 51 57 22 12 = true := vizMemCalc_run_51_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_57_2 : PLift (rest 51 57 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_57_2 : rest 51 57 34 = true := vizMemCalc_run_51_57_2.down
theorem row_51_57 : Rows 51 57 58 := single (bind run_51_57_0 (bind run_51_57_1 run_51_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_33_0 : PLift (cut 52 33 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_33_0 : cut 52 33 0 20 = true := vizMemCalc_run_52_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_33_1 : PLift (cut 52 33 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_33_1 : cut 52 33 20 10 = true := vizMemCalc_run_52_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_33_2 : PLift (cut 52 33 30 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_33_2 : cut 52 33 30 11 = true := vizMemCalc_run_52_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_33_3 : PLift (rest 52 33 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_33_3 : rest 52 33 41 = true := vizMemCalc_run_52_33_3.down
theorem row_52_33 : Rows 52 33 34 := single (bind run_52_33_0 (bind run_52_33_1 (bind run_52_33_2 run_52_33_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_93_0 : PLift (cut 52 93 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_93_0 : cut 52 93 0 8 = true := vizMemCalc_run_52_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_93_1 : PLift (cut 52 93 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_93_1 : cut 52 93 8 1 = true := vizMemCalc_run_52_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_93_2 : PLift (cut 52 93 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_93_2 : cut 52 93 9 4 = true := vizMemCalc_run_52_93_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_93_3 : PLift (cut 52 93 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_93_3 : cut 52 93 13 11 = true := vizMemCalc_run_52_93_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_93_4 : PLift (rest 52 93 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_93_4 : rest 52 93 24 = true := vizMemCalc_run_52_93_4.down
theorem row_52_93 : Rows 52 93 94 := single (bind run_52_93_0 (bind run_52_93_1 (bind run_52_93_2 (bind run_52_93_3 run_52_93_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_100_0 : PLift (rest 54 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_100_0 : rest 54 100 0 = true := vizMemCalc_run_54_100_0.down
theorem row_54_100 : Rows 54 100 101 := single run_54_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_82 : PLift (many 55 82 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_82 : many 55 82 2 = true := vizMemCalc_run_55_82.down
theorem row_55_82 : Rows 55 82 84 := block run_55_82

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_9_0 : PLift (cut 56 9 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_56_9_0 : cut 56 9 0 3 = true := vizMemCalc_run_56_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_9_1 : PLift (rest 56 9 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_56_9_1 : rest 56 9 3 = true := vizMemCalc_run_56_9_1.down
theorem row_56_9 : Rows 56 9 10 := single (bind run_56_9_0 run_56_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_7_0 : PLift (cut 58 7 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_7_0 : cut 58 7 0 25 = true := vizMemCalc_run_58_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_7_1 : PLift (rest 58 7 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_7_1 : rest 58 7 25 = true := vizMemCalc_run_58_7_1.down
theorem row_58_7 : Rows 58 7 8 := single (bind run_58_7_0 run_58_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_41_0 : PLift (cut 58 41 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_41_0 : cut 58 41 0 10 = true := vizMemCalc_run_58_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_41_1 : PLift (cut 58 41 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_41_1 : cut 58 41 10 12 = true := vizMemCalc_run_58_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_41_2 : PLift (cut 58 41 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_41_2 : cut 58 41 22 11 = true := vizMemCalc_run_58_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_41_3 : PLift (rest 58 41 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_41_3 : rest 58 41 33 = true := vizMemCalc_run_58_41_3.down
theorem row_58_41 : Rows 58 41 42 := single (bind run_58_41_0 (bind run_58_41_1 (bind run_58_41_2 run_58_41_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_24_0 : PLift (rest 63 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_24_0 : rest 63 24 0 = true := vizMemCalc_run_63_24_0.down
theorem row_63_24 : Rows 63 24 25 := single run_63_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_43_0 : PLift (rest 67 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_43_0 : rest 67 43 0 = true := vizMemCalc_run_67_43_0.down
theorem row_67_43 : Rows 67 43 44 := single run_67_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_88 : PLift (many 69 88 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_88 : many 69 88 2 = true := vizMemCalc_run_69_88.down
theorem row_69_88 : Rows 69 88 90 := block run_69_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_3 : PLift (many 70 3 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_3 : many 70 3 3 = true := vizMemCalc_run_70_3.down
theorem row_70_3 : Rows 70 3 6 := block run_70_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_99_0 : PLift (cut 70 99 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_99_0 : cut 70 99 0 7 = true := vizMemCalc_run_70_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_99_1 : PLift (rest 70 99 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_99_1 : rest 70 99 7 = true := vizMemCalc_run_70_99_1.down
theorem row_70_99 : Rows 70 99 100 := single (bind run_70_99_0 run_70_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_42_0 : PLift (cut 71 42 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_42_0 : cut 71 42 0 26 = true := vizMemCalc_run_71_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_42_1 : PLift (rest 71 42 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_42_1 : rest 71 42 26 = true := vizMemCalc_run_71_42_1.down
theorem row_71_42 : Rows 71 42 43 := single (bind run_71_42_0 run_71_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_80_0 : PLift (cut 72 80 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_80_0 : cut 72 80 0 10 = true := vizMemCalc_run_72_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_80_1 : PLift (cut 72 80 10 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_80_1 : cut 72 80 10 8 = true := vizMemCalc_run_72_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_80_2 : PLift (cut 72 80 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_80_2 : cut 72 80 18 2 = true := vizMemCalc_run_72_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_80_3 : PLift (rest 72 80 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_80_3 : rest 72 80 20 = true := vizMemCalc_run_72_80_3.down
theorem row_72_80 : Rows 72 80 81 := single (bind run_72_80_0 (bind run_72_80_1 (bind run_72_80_2 run_72_80_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_91_0 : PLift (cut 72 91 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_91_0 : cut 72 91 0 19 = true := vizMemCalc_run_72_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_91_1 : PLift (rest 72 91 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_91_1 : rest 72 91 19 = true := vizMemCalc_run_72_91_1.down
theorem row_72_91 : Rows 72 91 92 := single (bind run_72_91_0 run_72_91_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_91_0 : PLift (rest 73 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_91_0 : rest 73 91 0 = true := vizMemCalc_run_73_91_0.down
theorem row_73_91 : Rows 73 91 92 := single run_73_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_105_0 : PLift (rest 73 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_105_0 : rest 73 105 0 = true := vizMemCalc_run_73_105_0.down
theorem row_73_105 : Rows 73 105 106 := single run_73_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_9_0 : PLift (cut 74 9 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_9_0 : cut 74 9 0 12 = true := vizMemCalc_run_74_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_9_1 : PLift (cut 74 9 12 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_9_1 : cut 74 9 12 22 = true := vizMemCalc_run_74_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_9_2 : PLift (rest 74 9 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_9_2 : rest 74 9 34 = true := vizMemCalc_run_74_9_2.down
theorem row_74_9 : Rows 74 9 10 := single (bind run_74_9_0 (bind run_74_9_1 run_74_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_11_0 : PLift (cut 74 11 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_11_0 : cut 74 11 0 29 = true := vizMemCalc_run_74_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_11_1 : PLift (rest 74 11 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_11_1 : rest 74 11 29 = true := vizMemCalc_run_74_11_1.down
theorem row_74_11 : Rows 74 11 12 := single (bind run_74_11_0 run_74_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_29_0 : PLift (cut 74 29 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_29_0 : cut 74 29 0 18 = true := vizMemCalc_run_74_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_29_1 : PLift (cut 74 29 18 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_29_1 : cut 74 29 18 20 = true := vizMemCalc_run_74_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_29_2 : PLift (rest 74 29 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_29_2 : rest 74 29 38 = true := vizMemCalc_run_74_29_2.down
theorem row_74_29 : Rows 74 29 30 := single (bind run_74_29_0 (bind run_74_29_1 run_74_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_46_0 : PLift (cut 74 46 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_46_0 : cut 74 46 0 20 = true := vizMemCalc_run_74_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_46_1 : PLift (cut 74 46 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_46_1 : cut 74 46 20 7 = true := vizMemCalc_run_74_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_46_2 : PLift (cut 74 46 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_46_2 : cut 74 46 27 4 = true := vizMemCalc_run_74_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_46_3 : PLift (cut 74 46 31 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_46_3 : cut 74 46 31 11 = true := vizMemCalc_run_74_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_46_4 : PLift (rest 74 46 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_46_4 : rest 74 46 42 = true := vizMemCalc_run_74_46_4.down
theorem row_74_46 : Rows 74 46 47 := single (bind run_74_46_0 (bind run_74_46_1 (bind run_74_46_2 (bind run_74_46_3 run_74_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_0_0 : PLift (cut 75 0 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_0_0 : cut 75 0 0 19 = true := vizMemCalc_run_75_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_0_1 : PLift (cut 75 0 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_0_1 : cut 75 0 19 3 = true := vizMemCalc_run_75_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_0_2 : PLift (rest 75 0 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_0_2 : rest 75 0 22 = true := vizMemCalc_run_75_0_2.down
theorem row_75_0 : Rows 75 0 1 := single (bind run_75_0_0 (bind run_75_0_1 run_75_0_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_13_0 : PLift (cut 75 13 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_13_0 : cut 75 13 0 24 = true := vizMemCalc_run_75_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_13_1 : PLift (rest 75 13 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_13_1 : rest 75 13 24 = true := vizMemCalc_run_75_13_1.down
theorem row_75_13 : Rows 75 13 14 := single (bind run_75_13_0 run_75_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_1_0 : PLift (cut 82 1 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_1_0 : cut 82 1 0 18 = true := vizMemCalc_run_82_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_1_1 : PLift (rest 82 1 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_1_1 : rest 82 1 18 = true := vizMemCalc_run_82_1_1.down
theorem row_82_1 : Rows 82 1 2 := single (bind run_82_1_0 run_82_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_59_0 : PLift (cut 82 59 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_59_0 : cut 82 59 0 28 = true := vizMemCalc_run_82_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_59_1 : PLift (cut 82 59 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_59_1 : cut 82 59 28 4 = true := vizMemCalc_run_82_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_59_2 : PLift (cut 82 59 32 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_59_2 : cut 82 59 32 7 = true := vizMemCalc_run_82_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_59_3 : PLift (rest 82 59 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_59_3 : rest 82 59 39 = true := vizMemCalc_run_82_59_3.down
theorem row_82_59 : Rows 82 59 60 := single (bind run_82_59_0 (bind run_82_59_1 (bind run_82_59_2 run_82_59_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_74_0 : PLift (rest 82 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_74_0 : rest 82 74 0 = true := vizMemCalc_run_82_74_0.down
theorem row_82_74 : Rows 82 74 75 := single run_82_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_6_0 : PLift (cut 84 6 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_6_0 : cut 84 6 0 14 = true := vizMemCalc_run_84_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_6_1 : PLift (rest 84 6 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_6_1 : rest 84 6 14 = true := vizMemCalc_run_84_6_1.down
theorem row_84_6 : Rows 84 6 7 := single (bind run_84_6_0 run_84_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_20_0 : PLift (cut 84 20 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_20_0 : cut 84 20 0 14 = true := vizMemCalc_run_84_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_20_1 : PLift (rest 84 20 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_20_1 : rest 84 20 14 = true := vizMemCalc_run_84_20_1.down
theorem row_84_20 : Rows 84 20 21 := single (bind run_84_20_0 run_84_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_85_0 : PLift (cut 84 85 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_85_0 : cut 84 85 0 5 = true := vizMemCalc_run_84_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_85_1 : PLift (cut 84 85 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_85_1 : cut 84 85 5 4 = true := vizMemCalc_run_84_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_85_2 : PLift (rest 84 85 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_85_2 : rest 84 85 9 = true := vizMemCalc_run_84_85_2.down
theorem row_84_85 : Rows 84 85 86 := single (bind run_84_85_0 (bind run_84_85_1 run_84_85_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_52_0 : PLift (cut 87 52 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_52_0 : cut 87 52 0 16 = true := vizMemCalc_run_87_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_52_1 : PLift (cut 87 52 16 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_52_1 : cut 87 52 16 12 = true := vizMemCalc_run_87_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_52_2 : PLift (rest 87 52 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_52_2 : rest 87 52 28 = true := vizMemCalc_run_87_52_2.down
theorem row_87_52 : Rows 87 52 53 := single (bind run_87_52_0 (bind run_87_52_1 run_87_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_45_0 : PLift (cut 88 45 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_45_0 : cut 88 45 0 12 = true := vizMemCalc_run_88_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_45_1 : PLift (cut 88 45 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_45_1 : cut 88 45 12 5 = true := vizMemCalc_run_88_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_45_2 : PLift (cut 88 45 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_45_2 : cut 88 45 17 6 = true := vizMemCalc_run_88_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_45_3 : PLift (cut 88 45 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_45_3 : cut 88 45 23 8 = true := vizMemCalc_run_88_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_45_4 : PLift (cut 88 45 31 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_45_4 : cut 88 45 31 11 = true := vizMemCalc_run_88_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_45_5 : PLift (rest 88 45 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_45_5 : rest 88 45 42 = true := vizMemCalc_run_88_45_5.down
theorem row_88_45 : Rows 88 45 46 := single (bind run_88_45_0 (bind run_88_45_1 (bind run_88_45_2 (bind run_88_45_3 (bind run_88_45_4 run_88_45_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_95_0 : PLift (rest 88 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_95_0 : rest 88 95 0 = true := vizMemCalc_run_88_95_0.down
theorem row_88_95 : Rows 88 95 96 := single run_88_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_104_0 : PLift (rest 88 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_104_0 : rest 88 104 0 = true := vizMemCalc_run_88_104_0.down
theorem row_88_104 : Rows 88 104 105 := single run_88_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_21_0 : PLift (cut 90 21 0 41 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_21_0 : cut 90 21 0 41 = true := vizMemCalc_run_90_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_21_1 : PLift (rest 90 21 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_21_1 : rest 90 21 41 = true := vizMemCalc_run_90_21_1.down
theorem row_90_21 : Rows 90 21 22 := single (bind run_90_21_0 run_90_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_95_0 : PLift (cut 90 95 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_95_0 : cut 90 95 0 8 = true := vizMemCalc_run_90_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_95_1 : PLift (rest 90 95 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_95_1 : rest 90 95 8 = true := vizMemCalc_run_90_95_1.down
theorem row_90_95 : Rows 90 95 96 := single (bind run_90_95_0 run_90_95_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_64 : PLift (many 97 64 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_64 : many 97 64 2 = true := vizMemCalc_run_97_64.down
theorem row_97_64 : Rows 97 64 66 := block run_97_64

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_22_0 : PLift (cut 100 22 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_22_0 : cut 100 22 0 8 = true := vizMemCalc_run_100_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_22_1 : PLift (rest 100 22 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_22_1 : rest 100 22 8 = true := vizMemCalc_run_100_22_1.down
theorem row_100_22 : Rows 100 22 23 := single (bind run_100_22_0 run_100_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_31 : PLift (many 100 31 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_100_31 : many 100 31 2 = true := vizMemCalc_run_100_31.down
theorem row_100_31 : Rows 100 31 33 := block run_100_31

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_45_0 : PLift (cut 101 45 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_45_0 : cut 101 45 0 25 = true := vizMemCalc_run_101_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_45_1 : PLift (rest 101 45 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_45_1 : rest 101 45 25 = true := vizMemCalc_run_101_45_1.down
theorem row_101_45 : Rows 101 45 46 := single (bind run_101_45_0 run_101_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_20_0 : PLift (cut 103 20 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_20_0 : cut 103 20 0 3 = true := vizMemCalc_run_103_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_20_1 : PLift (cut 103 20 3 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_20_1 : cut 103 20 3 2 = true := vizMemCalc_run_103_20_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_20_2 : PLift (cut 103 20 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_20_2 : cut 103 20 5 3 = true := vizMemCalc_run_103_20_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_20_3 : PLift (cut 103 20 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_20_3 : cut 103 20 8 1 = true := vizMemCalc_run_103_20_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_20_4 : PLift (rest 103 20 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_20_4 : rest 103 20 9 = true := vizMemCalc_run_103_20_4.down
theorem row_103_20 : Rows 103 20 21 := single (bind run_103_20_0 (bind run_103_20_1 (bind run_103_20_2 (bind run_103_20_3 run_103_20_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_40_0 : PLift (cut 103 40 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_40_0 : cut 103 40 0 5 = true := vizMemCalc_run_103_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_40_1 : PLift (cut 103 40 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_40_1 : cut 103 40 5 3 = true := vizMemCalc_run_103_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_40_2 : PLift (cut 103 40 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_40_2 : cut 103 40 8 3 = true := vizMemCalc_run_103_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_40_3 : PLift (cut 103 40 11 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_40_3 : cut 103 40 11 1 = true := vizMemCalc_run_103_40_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_40_4 : PLift (rest 103 40 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_40_4 : rest 103 40 12 = true := vizMemCalc_run_103_40_4.down
theorem row_103_40 : Rows 103 40 41 := single (bind run_103_40_0 (bind run_103_40_1 (bind run_103_40_2 (bind run_103_40_3 run_103_40_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_70_0 : PLift (cut 103 70 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_70_0 : cut 103 70 0 5 = true := vizMemCalc_run_103_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_70_1 : PLift (rest 103 70 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_70_1 : rest 103 70 5 = true := vizMemCalc_run_103_70_1.down
theorem row_103_70 : Rows 103 70 71 := single (bind run_103_70_0 run_103_70_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_7_0 : PLift (rest 104 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_7_0 : rest 104 7 0 = true := vizMemCalc_run_104_7_0.down
theorem row_104_7 : Rows 104 7 8 := single run_104_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_18_0 : PLift (cut 105 18 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_18_0 : cut 105 18 0 6 = true := vizMemCalc_run_105_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_18_1 : PLift (cut 105 18 6 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_18_1 : cut 105 18 6 10 = true := vizMemCalc_run_105_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_18_2 : PLift (cut 105 18 16 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_18_2 : cut 105 18 16 13 = true := vizMemCalc_run_105_18_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_18_3 : PLift (rest 105 18 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_18_3 : rest 105 18 29 = true := vizMemCalc_run_105_18_3.down
theorem row_105_18 : Rows 105 18 19 := single (bind run_105_18_0 (bind run_105_18_1 (bind run_105_18_2 run_105_18_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_68_0 : PLift (rest 105 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_68_0 : rest 105 68 0 = true := vizMemCalc_run_105_68_0.down
theorem row_105_68 : Rows 105 68 69 := single run_105_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_102_0 : PLift (cut 105 102 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_102_0 : cut 105 102 0 4 = true := vizMemCalc_run_105_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_102_1 : PLift (cut 105 102 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_102_1 : cut 105 102 4 1 = true := vizMemCalc_run_105_102_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_102_2 : PLift (cut 105 102 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_102_2 : cut 105 102 5 3 = true := vizMemCalc_run_105_102_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_102_3 : PLift (rest 105 102 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_102_3 : rest 105 102 8 = true := vizMemCalc_run_105_102_3.down
theorem row_105_102 : Rows 105 102 103 := single (bind run_105_102_0 (bind run_105_102_1 (bind run_105_102_2 run_105_102_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_53_0 : PLift (rest 109 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_53_0 : rest 109 53 0 = true := vizMemCalc_run_109_53_0.down
theorem row_109_53 : Rows 109 53 54 := single run_109_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_29_0 : PLift (cut 118 29 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_29_0 : cut 118 29 0 17 = true := vizMemCalc_run_118_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_29_1 : PLift (rest 118 29 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_29_1 : rest 118 29 17 = true := vizMemCalc_run_118_29_1.down
theorem row_118_29 : Rows 118 29 30 := single (bind run_118_29_0 run_118_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_38_0 : PLift (cut 118 38 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_38_0 : cut 118 38 0 11 = true := vizMemCalc_run_118_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_38_1 : PLift (cut 118 38 11 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_38_1 : cut 118 38 11 10 = true := vizMemCalc_run_118_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_38_2 : PLift (cut 118 38 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_38_2 : cut 118 38 21 8 = true := vizMemCalc_run_118_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_38_3 : PLift (cut 118 38 29 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_38_3 : cut 118 38 29 2 = true := vizMemCalc_run_118_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_38_4 : PLift (rest 118 38 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_38_4 : rest 118 38 31 = true := vizMemCalc_run_118_38_4.down
theorem row_118_38 : Rows 118 38 39 := single (bind run_118_38_0 (bind run_118_38_1 (bind run_118_38_2 (bind run_118_38_3 run_118_38_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_67_0 : PLift (cut 118 67 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_67_0 : cut 118 67 0 12 = true := vizMemCalc_run_118_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_67_1 : PLift (rest 118 67 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_67_1 : rest 118 67 12 = true := vizMemCalc_run_118_67_1.down
theorem row_118_67 : Rows 118 67 68 := single (bind run_118_67_0 run_118_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_106_0 : PLift (rest 118 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_106_0 : rest 118 106 0 = true := vizMemCalc_run_118_106_0.down
theorem row_118_106 : Rows 118 106 107 := single run_118_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_110_0 : PLift (cut 118 110 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_110_0 : cut 118 110 0 8 = true := vizMemCalc_run_118_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_110_1 : PLift (cut 118 110 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_110_1 : cut 118 110 8 2 = true := vizMemCalc_run_118_110_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_110_2 : PLift (rest 118 110 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_110_2 : rest 118 110 10 = true := vizMemCalc_run_118_110_2.down
theorem row_118_110 : Rows 118 110 111 := single (bind run_118_110_0 (bind run_118_110_1 run_118_110_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_37_0 : PLift (cut 119 37 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_37_0 : cut 119 37 0 15 = true := vizMemCalc_run_119_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_37_1 : PLift (rest 119 37 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_37_1 : rest 119 37 15 = true := vizMemCalc_run_119_37_1.down
theorem row_119_37 : Rows 119 37 38 := single (bind run_119_37_0 run_119_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_41_0 : PLift (cut 119 41 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_41_0 : cut 119 41 0 10 = true := vizMemCalc_run_119_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_41_1 : PLift (cut 119 41 10 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_41_1 : cut 119 41 10 8 = true := vizMemCalc_run_119_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_41_2 : PLift (rest 119 41 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_41_2 : rest 119 41 18 = true := vizMemCalc_run_119_41_2.down
theorem row_119_41 : Rows 119 41 42 := single (bind run_119_41_0 (bind run_119_41_1 run_119_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_123_0 : PLift (rest 119 123 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_123_0 : rest 119 123 0 = true := vizMemCalc_run_119_123_0.down
theorem row_119_123 : Rows 119 123 124 := single run_119_123_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_8 : PLift (many 121 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_8 : many 121 8 2 = true := vizMemCalc_run_121_8.down
theorem row_121_8 : Rows 121 8 10 := block run_121_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_13_0 : PLift (cut 123 13 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_13_0 : cut 123 13 0 3 = true := vizMemCalc_run_123_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_13_1 : PLift (cut 123 13 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_13_1 : cut 123 13 3 1 = true := vizMemCalc_run_123_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_13_2 : PLift (cut 123 13 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_13_2 : cut 123 13 4 2 = true := vizMemCalc_run_123_13_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_13_3 : PLift (rest 123 13 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_13_3 : rest 123 13 6 = true := vizMemCalc_run_123_13_3.down
theorem row_123_13 : Rows 123 13 14 := single (bind run_123_13_0 (bind run_123_13_1 (bind run_123_13_2 run_123_13_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_57 : PLift (many 126 57 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_57 : many 126 57 5 = true := vizMemCalc_run_126_57.down
theorem row_126_57 : Rows 126 57 62 := block run_126_57

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_29_0 : PLift (rest 128 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_29_0 : rest 128 29 0 = true := vizMemCalc_run_128_29_0.down
theorem row_128_29 : Rows 128 29 30 := single run_128_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_72_0 : PLift (cut 129 72 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_72_0 : cut 129 72 0 8 = true := vizMemCalc_run_129_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_72_1 : PLift (rest 129 72 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_72_1 : rest 129 72 8 = true := vizMemCalc_run_129_72_1.down
theorem row_129_72 : Rows 129 72 73 := single (bind run_129_72_0 run_129_72_1)


end KTen.SupportBatch
