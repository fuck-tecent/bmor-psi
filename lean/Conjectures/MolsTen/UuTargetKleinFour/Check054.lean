import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_5_8_0 : PLift (rest 5 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_5_8_0 : rest 5 8 0 = true := vizMemCalc_run_5_8_0.down
theorem row_5_8 : Rows 5 8 9 := single run_5_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_10_0 : PLift (many 10 0 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_10_0 : many 10 0 8 = true := vizMemCalc_run_10_0.down
theorem row_10_0 : Rows 10 0 8 := block run_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_13_1_0 : PLift (cut 13 1 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_13_1_0 : cut 13 1 0 5 = true := vizMemCalc_run_13_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_13_1_1 : PLift (rest 13 1 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_13_1_1 : rest 13 1 5 = true := vizMemCalc_run_13_1_1.down
theorem row_13_1 : Rows 13 1 2 := single (bind run_13_1_0 run_13_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_10_0 : PLift (rest 16 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_16_10_0 : rest 16 10 0 = true := vizMemCalc_run_16_10_0.down
theorem row_16_10 : Rows 16 10 11 := single run_16_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_20_0 : PLift (rest 23 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_20_0 : rest 23 20 0 = true := vizMemCalc_run_23_20_0.down
theorem row_23_20 : Rows 23 20 21 := single run_23_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_30_0 : PLift (cut 25 30 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_30_0 : cut 25 30 0 9 = true := vizMemCalc_run_25_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_30_1 : PLift (rest 25 30 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_30_1 : rest 25 30 9 = true := vizMemCalc_run_25_30_1.down
theorem row_25_30 : Rows 25 30 31 := single (bind run_25_30_0 run_25_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_8 : PLift (many 37 8 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_8 : many 37 8 3 = true := vizMemCalc_run_37_8.down
theorem row_37_8 : Rows 37 8 11 := block run_37_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_36_0 : PLift (cut 48 36 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_36_0 : cut 48 36 0 12 = true := vizMemCalc_run_48_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_36_1 : PLift (cut 48 36 12 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_36_1 : cut 48 36 12 16 = true := vizMemCalc_run_48_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_36_2 : PLift (rest 48 36 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_36_2 : rest 48 36 28 = true := vizMemCalc_run_48_36_2.down
theorem row_48_36 : Rows 48 36 37 := single (bind run_48_36_0 (bind run_48_36_1 run_48_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_115_0 : PLift (rest 48 115 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_115_0 : rest 48 115 0 = true := vizMemCalc_run_48_115_0.down
theorem row_48_115 : Rows 48 115 116 := single run_48_115_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_0_0 : PLift (cut 49 0 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_0_0 : cut 49 0 0 27 = true := vizMemCalc_run_49_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_0_1 : PLift (rest 49 0 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_0_1 : rest 49 0 27 = true := vizMemCalc_run_49_0_1.down
theorem row_49_0 : Rows 49 0 1 := single (bind run_49_0_0 run_49_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_86_0 : PLift (cut 49 86 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_86_0 : cut 49 86 0 8 = true := vizMemCalc_run_49_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_86_1 : PLift (cut 49 86 8 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_86_1 : cut 49 86 8 10 = true := vizMemCalc_run_49_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_86_2 : PLift (cut 49 86 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_86_2 : cut 49 86 18 4 = true := vizMemCalc_run_49_86_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_86_3 : PLift (rest 49 86 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_86_3 : rest 49 86 22 = true := vizMemCalc_run_49_86_3.down
theorem row_49_86 : Rows 49 86 87 := single (bind run_49_86_0 (bind run_49_86_1 (bind run_49_86_2 run_49_86_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_56_0 : PLift (cut 52 56 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_56_0 : cut 52 56 0 35 = true := vizMemCalc_run_52_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_56_1 : PLift (cut 52 56 35 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_56_1 : cut 52 56 35 9 = true := vizMemCalc_run_52_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_56_2 : PLift (rest 52 56 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_56_2 : rest 52 56 44 = true := vizMemCalc_run_52_56_2.down
theorem row_52_56 : Rows 52 56 57 := single (bind run_52_56_0 (bind run_52_56_1 run_52_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_108_0 : PLift (cut 52 108 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_108_0 : cut 52 108 0 5 = true := vizMemCalc_run_52_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_108_1 : PLift (rest 52 108 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_108_1 : rest 52 108 5 = true := vizMemCalc_run_52_108_1.down
theorem row_52_108 : Rows 52 108 109 := single (bind run_52_108_0 run_52_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_34_0 : PLift (cut 54 34 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_34_0 : cut 54 34 0 17 = true := vizMemCalc_run_54_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_34_1 : PLift (cut 54 34 17 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_34_1 : cut 54 34 17 7 = true := vizMemCalc_run_54_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_34_2 : PLift (rest 54 34 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_34_2 : rest 54 34 24 = true := vizMemCalc_run_54_34_2.down
theorem row_54_34 : Rows 54 34 35 := single (bind run_54_34_0 (bind run_54_34_1 run_54_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_2_0 : PLift (rest 55 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_2_0 : rest 55 2 0 = true := vizMemCalc_run_55_2_0.down
theorem row_55_2 : Rows 55 2 3 := single run_55_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_8_0 : PLift (rest 55 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_8_0 : rest 55 8 0 = true := vizMemCalc_run_55_8_0.down
theorem row_55_8 : Rows 55 8 9 := single run_55_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_55_0 : PLift (cut 55 55 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_55_0 : cut 55 55 0 16 = true := vizMemCalc_run_55_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_55_1 : PLift (cut 55 55 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_55_1 : cut 55 55 16 7 = true := vizMemCalc_run_55_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_55_2 : PLift (cut 55 55 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_55_2 : cut 55 55 23 3 = true := vizMemCalc_run_55_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_55_3 : PLift (cut 55 55 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_55_3 : cut 55 55 26 4 = true := vizMemCalc_run_55_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_55_4 : PLift (rest 55 55 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_55_4 : rest 55 55 30 = true := vizMemCalc_run_55_55_4.down
theorem row_55_55 : Rows 55 55 56 := single (bind run_55_55_0 (bind run_55_55_1 (bind run_55_55_2 (bind run_55_55_3 run_55_55_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_78_0 : PLift (cut 59 78 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_78_0 : cut 59 78 0 16 = true := vizMemCalc_run_59_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_78_1 : PLift (rest 59 78 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_78_1 : rest 59 78 16 = true := vizMemCalc_run_59_78_1.down
theorem row_59_78 : Rows 59 78 79 := single (bind run_59_78_0 run_59_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_97_0 : PLift (cut 59 97 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_97_0 : cut 59 97 0 3 = true := vizMemCalc_run_59_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_97_1 : PLift (cut 59 97 3 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_97_1 : cut 59 97 3 2 = true := vizMemCalc_run_59_97_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_97_2 : PLift (cut 59 97 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_97_2 : cut 59 97 5 4 = true := vizMemCalc_run_59_97_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_97_3 : PLift (rest 59 97 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_97_3 : rest 59 97 9 = true := vizMemCalc_run_59_97_3.down
theorem row_59_97 : Rows 59 97 98 := single (bind run_59_97_0 (bind run_59_97_1 (bind run_59_97_2 run_59_97_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_64_38 : PLift (many 64 38 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_64_38 : many 64 38 8 = true := vizMemCalc_run_64_38.down
theorem row_64_38 : Rows 64 38 46 := block run_64_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_31 : PLift (many 66 31 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_31 : many 66 31 2 = true := vizMemCalc_run_66_31.down
theorem row_66_31 : Rows 66 31 33 := block run_66_31

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_73 : PLift (many 69 73 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_73 : many 69 73 2 = true := vizMemCalc_run_69_73.down
theorem row_69_73 : Rows 69 73 75 := block run_69_73

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_81_0 : PLift (cut 69 81 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_81_0 : cut 69 81 0 7 = true := vizMemCalc_run_69_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_81_1 : PLift (cut 69 81 7 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_81_1 : cut 69 81 7 12 = true := vizMemCalc_run_69_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_81_2 : PLift (rest 69 81 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_81_2 : rest 69 81 19 = true := vizMemCalc_run_69_81_2.down
theorem row_69_81 : Rows 69 81 82 := single (bind run_69_81_0 (bind run_69_81_1 run_69_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_57_0 : PLift (cut 70 57 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_57_0 : cut 70 57 0 7 = true := vizMemCalc_run_70_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_57_1 : PLift (cut 70 57 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_57_1 : cut 70 57 7 8 = true := vizMemCalc_run_70_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_57_2 : PLift (cut 70 57 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_57_2 : cut 70 57 15 6 = true := vizMemCalc_run_70_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_57_3 : PLift (cut 70 57 21 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_57_3 : cut 70 57 21 5 = true := vizMemCalc_run_70_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_57_4 : PLift (cut 70 57 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_57_4 : cut 70 57 26 6 = true := vizMemCalc_run_70_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_57_5 : PLift (cut 70 57 32 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_57_5 : cut 70 57 32 6 = true := vizMemCalc_run_70_57_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_57_6 : PLift (rest 70 57 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_57_6 : rest 70 57 38 = true := vizMemCalc_run_70_57_6.down
theorem row_70_57 : Rows 70 57 58 := single (bind run_70_57_0 (bind run_70_57_1 (bind run_70_57_2 (bind run_70_57_3 (bind run_70_57_4 (bind run_70_57_5 run_70_57_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_87 : PLift (many 71 87 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_87 : many 71 87 3 = true := vizMemCalc_run_71_87.down
theorem row_71_87 : Rows 71 87 90 := block run_71_87

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_13 : PLift (many 73 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_13 : many 73 13 2 = true := vizMemCalc_run_73_13.down
theorem row_73_13 : Rows 73 13 15 := block run_73_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_50_0 : PLift (cut 74 50 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_50_0 : cut 74 50 0 24 = true := vizMemCalc_run_74_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_50_1 : PLift (cut 74 50 24 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_50_1 : cut 74 50 24 14 = true := vizMemCalc_run_74_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_50_2 : PLift (cut 74 50 38 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_50_2 : cut 74 50 38 8 = true := vizMemCalc_run_74_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_50_3 : PLift (rest 74 50 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_50_3 : rest 74 50 46 = true := vizMemCalc_run_74_50_3.down
theorem row_74_50 : Rows 74 50 51 := single (bind run_74_50_0 (bind run_74_50_1 (bind run_74_50_2 run_74_50_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_89_0 : PLift (cut 74 89 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_89_0 : cut 74 89 0 17 = true := vizMemCalc_run_74_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_89_1 : PLift (rest 74 89 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_89_1 : rest 74 89 17 = true := vizMemCalc_run_74_89_1.down
theorem row_74_89 : Rows 74 89 90 := single (bind run_74_89_0 run_74_89_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_109_0 : PLift (cut 74 109 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_109_0 : cut 74 109 0 7 = true := vizMemCalc_run_74_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_109_1 : PLift (rest 74 109 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_109_1 : rest 74 109 7 = true := vizMemCalc_run_74_109_1.down
theorem row_74_109 : Rows 74 109 110 := single (bind run_74_109_0 run_74_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_126_0 : PLift (cut 74 126 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_126_0 : cut 74 126 0 4 = true := vizMemCalc_run_74_126_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_126_1 : PLift (cut 74 126 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_126_1 : cut 74 126 4 5 = true := vizMemCalc_run_74_126_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_126_2 : PLift (rest 74 126 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_126_2 : rest 74 126 9 = true := vizMemCalc_run_74_126_2.down
theorem row_74_126 : Rows 74 126 127 := single (bind run_74_126_0 (bind run_74_126_1 run_74_126_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_47_0 : PLift (cut 75 47 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_47_0 : cut 75 47 0 12 = true := vizMemCalc_run_75_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_47_1 : PLift (cut 75 47 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_47_1 : cut 75 47 12 6 = true := vizMemCalc_run_75_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_47_2 : PLift (cut 75 47 18 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_47_2 : cut 75 47 18 13 = true := vizMemCalc_run_75_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_47_3 : PLift (cut 75 47 31 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_47_3 : cut 75 47 31 3 = true := vizMemCalc_run_75_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_47_4 : PLift (cut 75 47 34 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_47_4 : cut 75 47 34 6 = true := vizMemCalc_run_75_47_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_47_5 : PLift (rest 75 47 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_47_5 : rest 75 47 40 = true := vizMemCalc_run_75_47_5.down
theorem row_75_47 : Rows 75 47 48 := single (bind run_75_47_0 (bind run_75_47_1 (bind run_75_47_2 (bind run_75_47_3 (bind run_75_47_4 run_75_47_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_120_0 : PLift (cut 75 120 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_120_0 : cut 75 120 0 7 = true := vizMemCalc_run_75_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_120_1 : PLift (rest 75 120 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_120_1 : rest 75 120 7 = true := vizMemCalc_run_75_120_1.down
theorem row_75_120 : Rows 75 120 121 := single (bind run_75_120_0 run_75_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_23_0 : PLift (cut 76 23 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_23_0 : cut 76 23 0 24 = true := vizMemCalc_run_76_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_23_1 : PLift (rest 76 23 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_23_1 : rest 76 23 24 = true := vizMemCalc_run_76_23_1.down
theorem row_76_23 : Rows 76 23 24 := single (bind run_76_23_0 run_76_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_28_0 : PLift (cut 76 28 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_28_0 : cut 76 28 0 28 = true := vizMemCalc_run_76_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_28_1 : PLift (rest 76 28 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_28_1 : rest 76 28 28 = true := vizMemCalc_run_76_28_1.down
theorem row_76_28 : Rows 76 28 29 := single (bind run_76_28_0 run_76_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_0 : PLift (cut 76 45 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_45_0 : cut 76 45 0 4 = true := vizMemCalc_run_76_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_1 : PLift (cut 76 45 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_45_1 : cut 76 45 4 5 = true := vizMemCalc_run_76_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_2 : PLift (cut 76 45 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_45_2 : cut 76 45 9 7 = true := vizMemCalc_run_76_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_3 : PLift (cut 76 45 16 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_45_3 : cut 76 45 16 8 = true := vizMemCalc_run_76_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_4 : PLift (cut 76 45 24 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_45_4 : cut 76 45 24 11 = true := vizMemCalc_run_76_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_5 : PLift (cut 76 45 35 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_45_5 : cut 76 45 35 7 = true := vizMemCalc_run_76_45_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_6 : PLift (cut 76 45 42 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_45_6 : cut 76 45 42 5 = true := vizMemCalc_run_76_45_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_45_7 : PLift (rest 76 45 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_45_7 : rest 76 45 47 = true := vizMemCalc_run_76_45_7.down
theorem row_76_45 : Rows 76 45 46 := single (bind run_76_45_0 (bind run_76_45_1 (bind run_76_45_2 (bind run_76_45_3 (bind run_76_45_4 (bind run_76_45_5 (bind run_76_45_6 run_76_45_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_40 : PLift (many 78 40 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_78_40 : many 78 40 11 = true := vizMemCalc_run_78_40.down
theorem row_78_40 : Rows 78 40 51 := block run_78_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_49 : PLift (many 79 49 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_49 : many 79 49 4 = true := vizMemCalc_run_79_49.down
theorem row_79_49 : Rows 79 49 53 := block run_79_49

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_67 : PLift (many 79 67 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_67 : many 79 67 2 = true := vizMemCalc_run_79_67.down
theorem row_79_67 : Rows 79 67 69 := block run_79_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_66_0 : PLift (rest 80 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_66_0 : rest 80 66 0 = true := vizMemCalc_run_80_66_0.down
theorem row_80_66 : Rows 80 66 67 := single run_80_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_76_0 : PLift (cut 80 76 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_76_0 : cut 80 76 0 15 = true := vizMemCalc_run_80_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_76_1 : PLift (rest 80 76 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_76_1 : rest 80 76 15 = true := vizMemCalc_run_80_76_1.down
theorem row_80_76 : Rows 80 76 77 := single (bind run_80_76_0 run_80_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_40_0 : PLift (rest 82 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_40_0 : rest 82 40 0 = true := vizMemCalc_run_82_40_0.down
theorem row_82_40 : Rows 82 40 41 := single run_82_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_99_0 : PLift (rest 82 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_99_0 : rest 82 99 0 = true := vizMemCalc_run_82_99_0.down
theorem row_82_99 : Rows 82 99 100 := single run_82_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_83 : PLift (many 84 83 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_83 : many 84 83 2 = true := vizMemCalc_run_84_83.down
theorem row_84_83 : Rows 84 83 85 := block run_84_83

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_104 : PLift (many 84 104 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_104 : many 84 104 2 = true := vizMemCalc_run_84_104.down
theorem row_84_104 : Rows 84 104 106 := block run_84_104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_9_0 : PLift (cut 85 9 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_9_0 : cut 85 9 0 6 = true := vizMemCalc_run_85_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_9_1 : PLift (rest 85 9 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_9_1 : rest 85 9 6 = true := vizMemCalc_run_85_9_1.down
theorem row_85_9 : Rows 85 9 10 := single (bind run_85_9_0 run_85_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_13_0 : PLift (cut 87 13 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_13_0 : cut 87 13 0 3 = true := vizMemCalc_run_87_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_13_1 : PLift (cut 87 13 3 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_13_1 : cut 87 13 3 4 = true := vizMemCalc_run_87_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_13_2 : PLift (cut 87 13 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_13_2 : cut 87 13 7 6 = true := vizMemCalc_run_87_13_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_13_3 : PLift (rest 87 13 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_13_3 : rest 87 13 13 = true := vizMemCalc_run_87_13_3.down
theorem row_87_13 : Rows 87 13 14 := single (bind run_87_13_0 (bind run_87_13_1 (bind run_87_13_2 run_87_13_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_19_0 : PLift (rest 87 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_19_0 : rest 87 19 0 = true := vizMemCalc_run_87_19_0.down
theorem row_87_19 : Rows 87 19 20 := single run_87_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_45_0 : PLift (cut 87 45 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_45_0 : cut 87 45 0 22 = true := vizMemCalc_run_87_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_45_1 : PLift (cut 87 45 22 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_45_1 : cut 87 45 22 9 = true := vizMemCalc_run_87_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_45_2 : PLift (cut 87 45 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_45_2 : cut 87 45 31 1 = true := vizMemCalc_run_87_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_45_3 : PLift (rest 87 45 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_45_3 : rest 87 45 32 = true := vizMemCalc_run_87_45_3.down
theorem row_87_45 : Rows 87 45 46 := single (bind run_87_45_0 (bind run_87_45_1 (bind run_87_45_2 run_87_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_14_0 : PLift (cut 88 14 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_14_0 : cut 88 14 0 21 = true := vizMemCalc_run_88_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_14_1 : PLift (cut 88 14 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_14_1 : cut 88 14 21 6 = true := vizMemCalc_run_88_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_14_2 : PLift (rest 88 14 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_14_2 : rest 88 14 27 = true := vizMemCalc_run_88_14_2.down
theorem row_88_14 : Rows 88 14 15 := single (bind run_88_14_0 (bind run_88_14_1 run_88_14_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_63_0 : PLift (cut 88 63 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_63_0 : cut 88 63 0 15 = true := vizMemCalc_run_88_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_63_1 : PLift (rest 88 63 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_63_1 : rest 88 63 15 = true := vizMemCalc_run_88_63_1.down
theorem row_88_63 : Rows 88 63 64 := single (bind run_88_63_0 run_88_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_70_0 : PLift (rest 88 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_70_0 : rest 88 70 0 = true := vizMemCalc_run_88_70_0.down
theorem row_88_70 : Rows 88 70 71 := single run_88_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_88_0 : PLift (rest 88 88 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_88_0 : rest 88 88 0 = true := vizMemCalc_run_88_88_0.down
theorem row_88_88 : Rows 88 88 89 := single run_88_88_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_103_0 : PLift (rest 88 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_103_0 : rest 88 103 0 = true := vizMemCalc_run_88_103_0.down
theorem row_88_103 : Rows 88 103 104 := single run_88_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_37_0 : PLift (cut 90 37 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_37_0 : cut 90 37 0 17 = true := vizMemCalc_run_90_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_37_1 : PLift (cut 90 37 17 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_37_1 : cut 90 37 17 11 = true := vizMemCalc_run_90_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_37_2 : PLift (cut 90 37 28 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_37_2 : cut 90 37 28 3 = true := vizMemCalc_run_90_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_37_3 : PLift (cut 90 37 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_37_3 : cut 90 37 31 4 = true := vizMemCalc_run_90_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_37_4 : PLift (cut 90 37 35 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_37_4 : cut 90 37 35 1 = true := vizMemCalc_run_90_37_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_37_5 : PLift (rest 90 37 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_37_5 : rest 90 37 36 = true := vizMemCalc_run_90_37_5.down
theorem row_90_37 : Rows 90 37 38 := single (bind run_90_37_0 (bind run_90_37_1 (bind run_90_37_2 (bind run_90_37_3 (bind run_90_37_4 run_90_37_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_115_0 : PLift (cut 90 115 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_115_0 : cut 90 115 0 4 = true := vizMemCalc_run_90_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_115_1 : PLift (cut 90 115 4 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_115_1 : cut 90 115 4 9 = true := vizMemCalc_run_90_115_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_115_2 : PLift (rest 90 115 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_115_2 : rest 90 115 13 = true := vizMemCalc_run_90_115_2.down
theorem row_90_115 : Rows 90 115 116 := single (bind run_90_115_0 (bind run_90_115_1 run_90_115_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_52_0 : PLift (cut 97 52 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_52_0 : cut 97 52 0 34 = true := vizMemCalc_run_97_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_52_1 : PLift (rest 97 52 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_52_1 : rest 97 52 34 = true := vizMemCalc_run_97_52_1.down
theorem row_97_52 : Rows 97 52 53 := single (bind run_97_52_0 run_97_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_71_0 : PLift (cut 97 71 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_71_0 : cut 97 71 0 7 = true := vizMemCalc_run_97_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_71_1 : PLift (rest 97 71 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_71_1 : rest 97 71 7 = true := vizMemCalc_run_97_71_1.down
theorem row_97_71 : Rows 97 71 72 := single (bind run_97_71_0 run_97_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_95_0 : PLift (rest 98 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_95_0 : rest 98 95 0 = true := vizMemCalc_run_98_95_0.down
theorem row_98_95 : Rows 98 95 96 := single run_98_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_118_0 : PLift (cut 98 118 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_118_0 : cut 98 118 0 7 = true := vizMemCalc_run_98_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_118_1 : PLift (rest 98 118 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_118_1 : rest 98 118 7 = true := vizMemCalc_run_98_118_1.down
theorem row_98_118 : Rows 98 118 119 := single (bind run_98_118_0 run_98_118_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_2_0 : PLift (rest 100 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_2_0 : rest 100 2 0 = true := vizMemCalc_run_100_2_0.down
theorem row_100_2 : Rows 100 2 3 := single run_100_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_5_0 : PLift (cut 105 5 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_5_0 : cut 105 5 0 12 = true := vizMemCalc_run_105_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_5_1 : PLift (cut 105 5 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_5_1 : cut 105 5 12 9 = true := vizMemCalc_run_105_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_5_2 : PLift (rest 105 5 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_5_2 : rest 105 5 21 = true := vizMemCalc_run_105_5_2.down
theorem row_105_5 : Rows 105 5 6 := single (bind run_105_5_0 (bind run_105_5_1 run_105_5_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_8_0 : PLift (cut 118 8 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_8_0 : cut 118 8 0 9 = true := vizMemCalc_run_118_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_8_1 : PLift (cut 118 8 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_8_1 : cut 118 8 9 1 = true := vizMemCalc_run_118_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_8_2 : PLift (rest 118 8 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_8_2 : rest 118 8 10 = true := vizMemCalc_run_118_8_2.down
theorem row_118_8 : Rows 118 8 9 := single (bind run_118_8_0 (bind run_118_8_1 run_118_8_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_20_0 : PLift (cut 118 20 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_20_0 : cut 118 20 0 22 = true := vizMemCalc_run_118_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_20_1 : PLift (rest 118 20 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_20_1 : rest 118 20 22 = true := vizMemCalc_run_118_20_1.down
theorem row_118_20 : Rows 118 20 21 := single (bind run_118_20_0 run_118_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_34_0 : PLift (cut 118 34 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_34_0 : cut 118 34 0 24 = true := vizMemCalc_run_118_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_34_1 : PLift (cut 118 34 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_34_1 : cut 118 34 24 5 = true := vizMemCalc_run_118_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_34_2 : PLift (cut 118 34 29 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_34_2 : cut 118 34 29 3 = true := vizMemCalc_run_118_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_34_3 : PLift (rest 118 34 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_34_3 : rest 118 34 32 = true := vizMemCalc_run_118_34_3.down
theorem row_118_34 : Rows 118 34 35 := single (bind run_118_34_0 (bind run_118_34_1 (bind run_118_34_2 run_118_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_35_0 : PLift (cut 119 35 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_35_0 : cut 119 35 0 18 = true := vizMemCalc_run_119_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_35_1 : PLift (cut 119 35 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_35_1 : cut 119 35 18 6 = true := vizMemCalc_run_119_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_35_2 : PLift (cut 119 35 24 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_35_2 : cut 119 35 24 10 = true := vizMemCalc_run_119_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_35_3 : PLift (rest 119 35 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_35_3 : rest 119 35 34 = true := vizMemCalc_run_119_35_3.down
theorem row_119_35 : Rows 119 35 36 := single (bind run_119_35_0 (bind run_119_35_1 (bind run_119_35_2 run_119_35_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_45_0 : PLift (cut 119 45 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_45_0 : cut 119 45 0 25 = true := vizMemCalc_run_119_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_45_1 : PLift (rest 119 45 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_45_1 : rest 119 45 25 = true := vizMemCalc_run_119_45_1.down
theorem row_119_45 : Rows 119 45 46 := single (bind run_119_45_0 run_119_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_91_0 : PLift (cut 119 91 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_91_0 : cut 119 91 0 8 = true := vizMemCalc_run_119_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_91_1 : PLift (cut 119 91 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_91_1 : cut 119 91 8 2 = true := vizMemCalc_run_119_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_91_2 : PLift (cut 119 91 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_91_2 : cut 119 91 10 5 = true := vizMemCalc_run_119_91_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_91_3 : PLift (cut 119 91 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_91_3 : cut 119 91 15 10 = true := vizMemCalc_run_119_91_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_91_4 : PLift (rest 119 91 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_91_4 : rest 119 91 25 = true := vizMemCalc_run_119_91_4.down
theorem row_119_91 : Rows 119 91 92 := single (bind run_119_91_0 (bind run_119_91_1 (bind run_119_91_2 (bind run_119_91_3 run_119_91_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_39_0 : PLift (cut 122 39 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_39_0 : cut 122 39 0 13 = true := vizMemCalc_run_122_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_39_1 : PLift (rest 122 39 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_39_1 : rest 122 39 13 = true := vizMemCalc_run_122_39_1.down
theorem row_122_39 : Rows 122 39 40 := single (bind run_122_39_0 run_122_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_57_0 : PLift (cut 122 57 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_57_0 : cut 122 57 0 12 = true := vizMemCalc_run_122_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_57_1 : PLift (cut 122 57 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_57_1 : cut 122 57 12 8 = true := vizMemCalc_run_122_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_57_2 : PLift (cut 122 57 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_57_2 : cut 122 57 20 12 = true := vizMemCalc_run_122_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_57_3 : PLift (rest 122 57 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_57_3 : rest 122 57 32 = true := vizMemCalc_run_122_57_3.down
theorem row_122_57 : Rows 122 57 58 := single (bind run_122_57_0 (bind run_122_57_1 (bind run_122_57_2 run_122_57_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_63_0 : PLift (cut 122 63 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_63_0 : cut 122 63 0 20 = true := vizMemCalc_run_122_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_63_1 : PLift (rest 122 63 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_63_1 : rest 122 63 20 = true := vizMemCalc_run_122_63_1.down
theorem row_122_63 : Rows 122 63 64 := single (bind run_122_63_0 run_122_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_21_0 : PLift (cut 123 21 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_21_0 : cut 123 21 0 6 = true := vizMemCalc_run_123_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_21_1 : PLift (rest 123 21 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_21_1 : rest 123 21 6 = true := vizMemCalc_run_123_21_1.down
theorem row_123_21 : Rows 123 21 22 := single (bind run_123_21_0 run_123_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_65_0 : PLift (cut 125 65 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_65_0 : cut 125 65 0 5 = true := vizMemCalc_run_125_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_65_1 : PLift (cut 125 65 5 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_65_1 : cut 125 65 5 9 = true := vizMemCalc_run_125_65_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_65_2 : PLift (rest 125 65 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_65_2 : rest 125 65 14 = true := vizMemCalc_run_125_65_2.down
theorem row_125_65 : Rows 125 65 66 := single (bind run_125_65_0 (bind run_125_65_1 run_125_65_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_100_0 : PLift (cut 125 100 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_100_0 : cut 125 100 0 5 = true := vizMemCalc_run_125_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_100_1 : PLift (rest 125 100 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_100_1 : rest 125 100 5 = true := vizMemCalc_run_125_100_1.down
theorem row_125_100 : Rows 125 100 101 := single (bind run_125_100_0 run_125_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_42 : PLift (many 126 42 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_42 : many 126 42 2 = true := vizMemCalc_run_126_42.down
theorem row_126_42 : Rows 126 42 44 := block run_126_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_60_0 : PLift (cut 128 60 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_60_0 : cut 128 60 0 8 = true := vizMemCalc_run_128_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_60_1 : PLift (rest 128 60 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_60_1 : rest 128 60 8 = true := vizMemCalc_run_128_60_1.down
theorem row_128_60 : Rows 128 60 61 := single (bind run_128_60_0 run_128_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_104_0 : PLift (rest 129 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_104_0 : rest 129 104 0 = true := vizMemCalc_run_129_104_0.down
theorem row_129_104 : Rows 129 104 105 := single run_129_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_13 : PLift (many 130 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_130_13 : many 130 13 2 = true := vizMemCalc_run_130_13.down
theorem row_130_13 : Rows 130 13 15 := block run_130_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_28_0 : PLift (rest 130 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_28_0 : rest 130 28 0 = true := vizMemCalc_run_130_28_0.down
theorem row_130_28 : Rows 130 28 29 := single run_130_28_0


end KTen.SupportBatch
