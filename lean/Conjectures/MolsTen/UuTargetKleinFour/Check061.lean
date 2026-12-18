import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_20 : PLift (many 16 20 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_16_20 : many 16 20 10 = true := vizMemCalc_run_16_20.down
theorem row_16_20 : Rows 16 20 30 := block run_16_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_2_0 : PLift (rest 28 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_2_0 : rest 28 2 0 = true := vizMemCalc_run_28_2_0.down
theorem row_28_2 : Rows 28 2 3 := single run_28_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_35_7 : PLift (many 35 7 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_35_7 : many 35 7 4 = true := vizMemCalc_run_35_7.down
theorem row_35_7 : Rows 35 7 11 := block run_35_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_7_0 : PLift (cut 38 7 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_38_7_0 : cut 38 7 0 4 = true := vizMemCalc_run_38_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_7_1 : PLift (rest 38 7 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_7_1 : rest 38 7 4 = true := vizMemCalc_run_38_7_1.down
theorem row_38_7 : Rows 38 7 8 := single (bind run_38_7_0 run_38_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_31_0 : PLift (rest 44 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_44_31_0 : rest 44 31 0 = true := vizMemCalc_run_44_31_0.down
theorem row_44_31 : Rows 44 31 32 := single run_44_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_32_0 : PLift (rest 45 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_32_0 : rest 45 32 0 = true := vizMemCalc_run_45_32_0.down
theorem row_45_32 : Rows 45 32 33 := single run_45_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_54_0 : PLift (cut 45 54 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_54_0 : cut 45 54 0 14 = true := vizMemCalc_run_45_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_54_1 : PLift (cut 45 54 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_54_1 : cut 45 54 14 1 = true := vizMemCalc_run_45_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_54_2 : PLift (cut 45 54 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_54_2 : cut 45 54 15 4 = true := vizMemCalc_run_45_54_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_54_3 : PLift (cut 45 54 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_54_3 : cut 45 54 19 2 = true := vizMemCalc_run_45_54_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_54_4 : PLift (rest 45 54 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_54_4 : rest 45 54 21 = true := vizMemCalc_run_45_54_4.down
theorem row_45_54 : Rows 45 54 55 := single (bind run_45_54_0 (bind run_45_54_1 (bind run_45_54_2 (bind run_45_54_3 run_45_54_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_62_0 : PLift (cut 46 62 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_62_0 : cut 46 62 0 20 = true := vizMemCalc_run_46_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_62_1 : PLift (cut 46 62 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_62_1 : cut 46 62 20 1 = true := vizMemCalc_run_46_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_62_2 : PLift (rest 46 62 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_62_2 : rest 46 62 21 = true := vizMemCalc_run_46_62_2.down
theorem row_46_62 : Rows 46 62 63 := single (bind run_46_62_0 (bind run_46_62_1 run_46_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_0_0 : PLift (cut 47 0 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_0_0 : cut 47 0 0 12 = true := vizMemCalc_run_47_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_0_1 : PLift (rest 47 0 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_0_1 : rest 47 0 12 = true := vizMemCalc_run_47_0_1.down
theorem row_47_0 : Rows 47 0 1 := single (bind run_47_0_0 run_47_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_120_0 : PLift (rest 49 120 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_120_0 : rest 49 120 0 = true := vizMemCalc_run_49_120_0.down
theorem row_49_120 : Rows 49 120 121 := single run_49_120_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_26_0 : PLift (cut 50 26 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_26_0 : cut 50 26 0 17 = true := vizMemCalc_run_50_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_26_1 : PLift (cut 50 26 17 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_26_1 : cut 50 26 17 17 = true := vizMemCalc_run_50_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_26_2 : PLift (cut 50 26 34 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_26_2 : cut 50 26 34 1 = true := vizMemCalc_run_50_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_26_3 : PLift (rest 50 26 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_26_3 : rest 50 26 35 = true := vizMemCalc_run_50_26_3.down
theorem row_50_26 : Rows 50 26 27 := single (bind run_50_26_0 (bind run_50_26_1 (bind run_50_26_2 run_50_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_120_0 : PLift (cut 50 120 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_120_0 : cut 50 120 0 7 = true := vizMemCalc_run_50_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_120_1 : PLift (rest 50 120 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_120_1 : rest 50 120 7 = true := vizMemCalc_run_50_120_1.down
theorem row_50_120 : Rows 50 120 121 := single (bind run_50_120_0 run_50_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_60_0 : PLift (cut 51 60 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_60_0 : cut 51 60 0 20 = true := vizMemCalc_run_51_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_60_1 : PLift (rest 51 60 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_60_1 : rest 51 60 20 = true := vizMemCalc_run_51_60_1.down
theorem row_51_60 : Rows 51 60 61 := single (bind run_51_60_0 run_51_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_89 : PLift (many 51 89 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_89 : many 51 89 5 = true := vizMemCalc_run_51_89.down
theorem row_51_89 : Rows 51 89 94 := block run_51_89

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_75_0 : PLift (cut 52 75 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_75_0 : cut 52 75 0 7 = true := vizMemCalc_run_52_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_75_1 : PLift (cut 52 75 7 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_75_1 : cut 52 75 7 9 = true := vizMemCalc_run_52_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_75_2 : PLift (cut 52 75 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_75_2 : cut 52 75 16 6 = true := vizMemCalc_run_52_75_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_75_3 : PLift (rest 52 75 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_75_3 : rest 52 75 22 = true := vizMemCalc_run_52_75_3.down
theorem row_52_75 : Rows 52 75 76 := single (bind run_52_75_0 (bind run_52_75_1 (bind run_52_75_2 run_52_75_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_53_0 : PLift (rest 54 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_53_0 : rest 54 53 0 = true := vizMemCalc_run_54_53_0.down
theorem row_54_53 : Rows 54 53 54 := single run_54_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_94_0 : PLift (rest 54 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_94_0 : rest 54 94 0 = true := vizMemCalc_run_54_94_0.down
theorem row_54_94 : Rows 54 94 95 := single run_54_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_25_0 : PLift (cut 55 25 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_25_0 : cut 55 25 0 21 = true := vizMemCalc_run_55_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_25_1 : PLift (cut 55 25 21 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_25_1 : cut 55 25 21 10 = true := vizMemCalc_run_55_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_25_2 : PLift (rest 55 25 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_25_2 : rest 55 25 31 = true := vizMemCalc_run_55_25_2.down
theorem row_55_25 : Rows 55 25 26 := single (bind run_55_25_0 (bind run_55_25_1 run_55_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_47_0 : PLift (cut 55 47 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_47_0 : cut 55 47 0 15 = true := vizMemCalc_run_55_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_47_1 : PLift (cut 55 47 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_47_1 : cut 55 47 15 2 = true := vizMemCalc_run_55_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_47_2 : PLift (cut 55 47 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_47_2 : cut 55 47 17 2 = true := vizMemCalc_run_55_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_47_3 : PLift (cut 55 47 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_47_3 : cut 55 47 19 3 = true := vizMemCalc_run_55_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_47_4 : PLift (cut 55 47 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_47_4 : cut 55 47 22 6 = true := vizMemCalc_run_55_47_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_47_5 : PLift (cut 55 47 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_47_5 : cut 55 47 28 4 = true := vizMemCalc_run_55_47_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_47_6 : PLift (rest 55 47 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_47_6 : rest 55 47 32 = true := vizMemCalc_run_55_47_6.down
theorem row_55_47 : Rows 55 47 48 := single (bind run_55_47_0 (bind run_55_47_1 (bind run_55_47_2 (bind run_55_47_3 (bind run_55_47_4 (bind run_55_47_5 run_55_47_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_6 : PLift (many 56 6 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_56_6 : many 56 6 2 = true := vizMemCalc_run_56_6.down
theorem row_56_6 : Rows 56 6 8 := block run_56_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_64_0 : PLift (cut 58 64 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_64_0 : cut 58 64 0 13 = true := vizMemCalc_run_58_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_64_1 : PLift (rest 58 64 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_64_1 : rest 58 64 13 = true := vizMemCalc_run_58_64_1.down
theorem row_58_64 : Rows 58 64 65 := single (bind run_58_64_0 run_58_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_126_0 : PLift (rest 59 126 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_126_0 : rest 59 126 0 = true := vizMemCalc_run_59_126_0.down
theorem row_59_126 : Rows 59 126 127 := single run_59_126_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_130 : PLift (many 59 130 31 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_59_130 : many 59 130 31 = true := vizMemCalc_run_59_130.down
theorem row_59_130 : Rows 59 130 161 := block run_59_130

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_5 : PLift (many 65 5 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_5 : many 65 5 4 = true := vizMemCalc_run_65_5.down
theorem row_65_5 : Rows 65 5 9 := block run_65_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_38_0 : PLift (rest 67 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_38_0 : rest 67 38 0 = true := vizMemCalc_run_67_38_0.down
theorem row_67_38 : Rows 67 38 39 := single run_67_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_52_0 : PLift (cut 67 52 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_52_0 : cut 67 52 0 9 = true := vizMemCalc_run_67_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_52_1 : PLift (rest 67 52 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_52_1 : rest 67 52 9 = true := vizMemCalc_run_67_52_1.down
theorem row_67_52 : Rows 67 52 53 := single (bind run_67_52_0 run_67_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_47_0 : PLift (rest 70 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_47_0 : rest 70 47 0 = true := vizMemCalc_run_70_47_0.down
theorem row_70_47 : Rows 70 47 48 := single run_70_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_78_0 : PLift (cut 71 78 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_78_0 : cut 71 78 0 8 = true := vizMemCalc_run_71_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_78_1 : PLift (cut 71 78 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_78_1 : cut 71 78 8 7 = true := vizMemCalc_run_71_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_78_2 : PLift (cut 71 78 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_78_2 : cut 71 78 15 5 = true := vizMemCalc_run_71_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_78_3 : PLift (rest 71 78 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_78_3 : rest 71 78 20 = true := vizMemCalc_run_71_78_3.down
theorem row_71_78 : Rows 71 78 79 := single (bind run_71_78_0 (bind run_71_78_1 (bind run_71_78_2 run_71_78_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_86_0 : PLift (cut 71 86 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_86_0 : cut 71 86 0 8 = true := vizMemCalc_run_71_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_86_1 : PLift (cut 71 86 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_86_1 : cut 71 86 8 11 = true := vizMemCalc_run_71_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_86_2 : PLift (rest 71 86 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_86_2 : rest 71 86 19 = true := vizMemCalc_run_71_86_2.down
theorem row_71_86 : Rows 71 86 87 := single (bind run_71_86_0 (bind run_71_86_1 run_71_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_26_0 : PLift (cut 73 26 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_26_0 : cut 73 26 0 15 = true := vizMemCalc_run_73_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_26_1 : PLift (cut 73 26 15 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_26_1 : cut 73 26 15 18 = true := vizMemCalc_run_73_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_26_2 : PLift (rest 73 26 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_26_2 : rest 73 26 33 = true := vizMemCalc_run_73_26_2.down
theorem row_73_26 : Rows 73 26 27 := single (bind run_73_26_0 (bind run_73_26_1 run_73_26_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_28_0 : PLift (cut 73 28 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_28_0 : cut 73 28 0 35 = true := vizMemCalc_run_73_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_28_1 : PLift (rest 73 28 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_28_1 : rest 73 28 35 = true := vizMemCalc_run_73_28_1.down
theorem row_73_28 : Rows 73 28 29 := single (bind run_73_28_0 run_73_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_120_0 : PLift (cut 74 120 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_120_0 : cut 74 120 0 11 = true := vizMemCalc_run_74_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_120_1 : PLift (rest 74 120 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_120_1 : rest 74 120 11 = true := vizMemCalc_run_74_120_1.down
theorem row_74_120 : Rows 74 120 121 := single (bind run_74_120_0 run_74_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_48_0 : PLift (cut 75 48 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_48_0 : cut 75 48 0 11 = true := vizMemCalc_run_75_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_48_1 : PLift (cut 75 48 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_48_1 : cut 75 48 11 7 = true := vizMemCalc_run_75_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_48_2 : PLift (cut 75 48 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_48_2 : cut 75 48 18 8 = true := vizMemCalc_run_75_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_48_3 : PLift (cut 75 48 26 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_48_3 : cut 75 48 26 3 = true := vizMemCalc_run_75_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_48_4 : PLift (cut 75 48 29 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_48_4 : cut 75 48 29 4 = true := vizMemCalc_run_75_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_48_5 : PLift (cut 75 48 33 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_48_5 : cut 75 48 33 4 = true := vizMemCalc_run_75_48_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_48_6 : PLift (rest 75 48 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_48_6 : rest 75 48 37 = true := vizMemCalc_run_75_48_6.down
theorem row_75_48 : Rows 75 48 49 := single (bind run_75_48_0 (bind run_75_48_1 (bind run_75_48_2 (bind run_75_48_3 (bind run_75_48_4 (bind run_75_48_5 run_75_48_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_83_0 : PLift (cut 75 83 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_83_0 : cut 75 83 0 6 = true := vizMemCalc_run_75_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_83_1 : PLift (cut 75 83 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_83_1 : cut 75 83 6 6 = true := vizMemCalc_run_75_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_83_2 : PLift (cut 75 83 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_83_2 : cut 75 83 12 10 = true := vizMemCalc_run_75_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_83_3 : PLift (rest 75 83 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_83_3 : rest 75 83 22 = true := vizMemCalc_run_75_83_3.down
theorem row_75_83 : Rows 75 83 84 := single (bind run_75_83_0 (bind run_75_83_1 (bind run_75_83_2 run_75_83_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_71_0 : PLift (cut 76 71 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_71_0 : cut 76 71 0 16 = true := vizMemCalc_run_76_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_71_1 : PLift (rest 76 71 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_71_1 : rest 76 71 16 = true := vizMemCalc_run_76_71_1.down
theorem row_76_71 : Rows 76 71 72 := single (bind run_76_71_0 run_76_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_110_0 : PLift (cut 76 110 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_110_0 : cut 76 110 0 7 = true := vizMemCalc_run_76_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_110_1 : PLift (rest 76 110 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_110_1 : rest 76 110 7 = true := vizMemCalc_run_76_110_1.down
theorem row_76_110 : Rows 76 110 111 := single (bind run_76_110_0 run_76_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_19_0 : PLift (rest 78 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_19_0 : rest 78 19 0 = true := vizMemCalc_run_78_19_0.down
theorem row_78_19 : Rows 78 19 20 := single run_78_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_47_0 : PLift (rest 80 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_47_0 : rest 80 47 0 = true := vizMemCalc_run_80_47_0.down
theorem row_80_47 : Rows 80 47 48 := single run_80_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_44_0 : PLift (cut 81 44 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_44_0 : cut 81 44 0 17 = true := vizMemCalc_run_81_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_44_1 : PLift (cut 81 44 17 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_44_1 : cut 81 44 17 12 = true := vizMemCalc_run_81_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_44_2 : PLift (rest 81 44 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_44_2 : rest 81 44 29 = true := vizMemCalc_run_81_44_2.down
theorem row_81_44 : Rows 81 44 45 := single (bind run_81_44_0 (bind run_81_44_1 run_81_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_49_0 : PLift (cut 81 49 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_49_0 : cut 81 49 0 21 = true := vizMemCalc_run_81_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_49_1 : PLift (rest 81 49 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_49_1 : rest 81 49 21 = true := vizMemCalc_run_81_49_1.down
theorem row_81_49 : Rows 81 49 50 := single (bind run_81_49_0 run_81_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_2_0 : PLift (cut 82 2 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_2_0 : cut 82 2 0 15 = true := vizMemCalc_run_82_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_2_1 : PLift (rest 82 2 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_2_1 : rest 82 2 15 = true := vizMemCalc_run_82_2_1.down
theorem row_82_2 : Rows 82 2 3 := single (bind run_82_2_0 run_82_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_18_0 : PLift (cut 82 18 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_18_0 : cut 82 18 0 19 = true := vizMemCalc_run_82_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_18_1 : PLift (rest 82 18 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_18_1 : rest 82 18 19 = true := vizMemCalc_run_82_18_1.down
theorem row_82_18 : Rows 82 18 19 := single (bind run_82_18_0 run_82_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_54_0 : PLift (rest 82 54 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_54_0 : rest 82 54 0 = true := vizMemCalc_run_82_54_0.down
theorem row_82_54 : Rows 82 54 55 := single run_82_54_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_56_0 : PLift (cut 82 56 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_56_0 : cut 82 56 0 27 = true := vizMemCalc_run_82_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_56_1 : PLift (rest 82 56 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_56_1 : rest 82 56 27 = true := vizMemCalc_run_82_56_1.down
theorem row_82_56 : Rows 82 56 57 := single (bind run_82_56_0 run_82_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_44_0 : PLift (cut 84 44 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_44_0 : cut 84 44 0 22 = true := vizMemCalc_run_84_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_44_1 : PLift (cut 84 44 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_44_1 : cut 84 44 22 10 = true := vizMemCalc_run_84_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_44_2 : PLift (rest 84 44 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_44_2 : rest 84 44 32 = true := vizMemCalc_run_84_44_2.down
theorem row_84_44 : Rows 84 44 45 := single (bind run_84_44_0 (bind run_84_44_1 run_84_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_86_0 : PLift (cut 84 86 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_86_0 : cut 84 86 0 6 = true := vizMemCalc_run_84_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_86_1 : PLift (rest 84 86 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_86_1 : rest 84 86 6 = true := vizMemCalc_run_84_86_1.down
theorem row_84_86 : Rows 84 86 87 := single (bind run_84_86_0 run_84_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_26_0 : PLift (rest 85 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_26_0 : rest 85 26 0 = true := vizMemCalc_run_85_26_0.down
theorem row_85_26 : Rows 85 26 27 := single run_85_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_28_0 : PLift (rest 86 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_28_0 : rest 86 28 0 = true := vizMemCalc_run_86_28_0.down
theorem row_86_28 : Rows 86 28 29 := single run_86_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_98_0 : PLift (cut 88 98 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_98_0 : cut 88 98 0 8 = true := vizMemCalc_run_88_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_98_1 : PLift (rest 88 98 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_98_1 : rest 88 98 8 = true := vizMemCalc_run_88_98_1.down
theorem row_88_98 : Rows 88 98 99 := single (bind run_88_98_0 run_88_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_101_0 : PLift (cut 88 101 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_101_0 : cut 88 101 0 3 = true := vizMemCalc_run_88_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_101_1 : PLift (rest 88 101 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_101_1 : rest 88 101 3 = true := vizMemCalc_run_88_101_1.down
theorem row_88_101 : Rows 88 101 102 := single (bind run_88_101_0 run_88_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_109_0 : PLift (cut 88 109 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_109_0 : cut 88 109 0 9 = true := vizMemCalc_run_88_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_109_1 : PLift (cut 88 109 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_109_1 : cut 88 109 9 5 = true := vizMemCalc_run_88_109_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_109_2 : PLift (rest 88 109 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_109_2 : rest 88 109 14 = true := vizMemCalc_run_88_109_2.down
theorem row_88_109 : Rows 88 109 110 := single (bind run_88_109_0 (bind run_88_109_1 run_88_109_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_0 : PLift (cut 90 7 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_7_0 : cut 90 7 0 1 = true := vizMemCalc_run_90_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_1 : PLift (cut 90 7 1 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_7_1 : cut 90 7 1 6 = true := vizMemCalc_run_90_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_2 : PLift (cut 90 7 7 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_7_2 : cut 90 7 7 14 = true := vizMemCalc_run_90_7_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_3 : PLift (cut 90 7 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_7_3 : cut 90 7 21 9 = true := vizMemCalc_run_90_7_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_4 : PLift (cut 90 7 30 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_7_4 : cut 90 7 30 4 = true := vizMemCalc_run_90_7_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_5 : PLift (cut 90 7 34 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_7_5 : cut 90 7 34 1 = true := vizMemCalc_run_90_7_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_6 : PLift (cut 90 7 35 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_7_6 : cut 90 7 35 1 = true := vizMemCalc_run_90_7_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_7_7 : PLift (rest 90 7 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_7_7 : rest 90 7 36 = true := vizMemCalc_run_90_7_7.down
theorem row_90_7 : Rows 90 7 8 := single (bind run_90_7_0 (bind run_90_7_1 (bind run_90_7_2 (bind run_90_7_3 (bind run_90_7_4 (bind run_90_7_5 (bind run_90_7_6 run_90_7_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_19_0 : PLift (cut 90 19 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_19_0 : cut 90 19 0 35 = true := vizMemCalc_run_90_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_19_1 : PLift (rest 90 19 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_19_1 : rest 90 19 35 = true := vizMemCalc_run_90_19_1.down
theorem row_90_19 : Rows 90 19 20 := single (bind run_90_19_0 run_90_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_119_0 : PLift (cut 90 119 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_119_0 : cut 90 119 0 6 = true := vizMemCalc_run_90_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_119_1 : PLift (cut 90 119 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_119_1 : cut 90 119 6 2 = true := vizMemCalc_run_90_119_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_119_2 : PLift (rest 90 119 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_119_2 : rest 90 119 8 = true := vizMemCalc_run_90_119_2.down
theorem row_90_119 : Rows 90 119 120 := single (bind run_90_119_0 (bind run_90_119_1 run_90_119_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_95_5 : PLift (many 95 5 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_95_5 : many 95 5 7 = true := vizMemCalc_run_95_5.down
theorem row_95_5 : Rows 95 5 12 := block run_95_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_5 : PLift (many 97 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_5 : many 97 5 2 = true := vizMemCalc_run_97_5.down
theorem row_97_5 : Rows 97 5 7 := block run_97_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_14_0 : PLift (rest 97 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_14_0 : rest 97 14 0 = true := vizMemCalc_run_97_14_0.down
theorem row_97_14 : Rows 97 14 15 := single run_97_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_16_0 : PLift (rest 97 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_16_0 : rest 97 16 0 = true := vizMemCalc_run_97_16_0.down
theorem row_97_16 : Rows 97 16 17 := single run_97_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_43_0 : PLift (cut 97 43 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_43_0 : cut 97 43 0 14 = true := vizMemCalc_run_97_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_43_1 : PLift (cut 97 43 14 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_43_1 : cut 97 43 14 27 = true := vizMemCalc_run_97_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_43_2 : PLift (rest 97 43 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_43_2 : rest 97 43 41 = true := vizMemCalc_run_97_43_2.down
theorem row_97_43 : Rows 97 43 44 := single (bind run_97_43_0 (bind run_97_43_1 run_97_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_8_0 : PLift (cut 98 8 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_8_0 : cut 98 8 0 10 = true := vizMemCalc_run_98_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_8_1 : PLift (cut 98 8 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_8_1 : cut 98 8 10 2 = true := vizMemCalc_run_98_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_8_2 : PLift (cut 98 8 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_8_2 : cut 98 8 12 12 = true := vizMemCalc_run_98_8_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_8_3 : PLift (rest 98 8 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_8_3 : rest 98 8 24 = true := vizMemCalc_run_98_8_3.down
theorem row_98_8 : Rows 98 8 9 := single (bind run_98_8_0 (bind run_98_8_1 (bind run_98_8_2 run_98_8_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_57_0 : PLift (cut 98 57 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_57_0 : cut 98 57 0 10 = true := vizMemCalc_run_98_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_57_1 : PLift (cut 98 57 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_57_1 : cut 98 57 10 11 = true := vizMemCalc_run_98_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_57_2 : PLift (cut 98 57 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_57_2 : cut 98 57 21 7 = true := vizMemCalc_run_98_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_57_3 : PLift (cut 98 57 28 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_57_3 : cut 98 57 28 2 = true := vizMemCalc_run_98_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_57_4 : PLift (rest 98 57 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_57_4 : rest 98 57 30 = true := vizMemCalc_run_98_57_4.down
theorem row_98_57 : Rows 98 57 58 := single (bind run_98_57_0 (bind run_98_57_1 (bind run_98_57_2 (bind run_98_57_3 run_98_57_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_19_0 : PLift (cut 101 19 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_19_0 : cut 101 19 0 8 = true := vizMemCalc_run_101_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_19_1 : PLift (cut 101 19 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_19_1 : cut 101 19 8 1 = true := vizMemCalc_run_101_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_19_2 : PLift (rest 101 19 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_19_2 : rest 101 19 9 = true := vizMemCalc_run_101_19_2.down
theorem row_101_19 : Rows 101 19 20 := single (bind run_101_19_0 (bind run_101_19_1 run_101_19_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_28_0 : PLift (cut 102 28 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_28_0 : cut 102 28 0 28 = true := vizMemCalc_run_102_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_28_1 : PLift (rest 102 28 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_28_1 : rest 102 28 28 = true := vizMemCalc_run_102_28_1.down
theorem row_102_28 : Rows 102 28 29 := single (bind run_102_28_0 run_102_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_10 : PLift (many 103 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_10 : many 103 10 2 = true := vizMemCalc_run_103_10.down
theorem row_103_10 : Rows 103 10 12 := block run_103_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_26_0 : PLift (cut 105 26 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_26_0 : cut 105 26 0 21 = true := vizMemCalc_run_105_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_26_1 : PLift (cut 105 26 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_26_1 : cut 105 26 21 6 = true := vizMemCalc_run_105_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_26_2 : PLift (cut 105 26 27 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_26_2 : cut 105 26 27 11 = true := vizMemCalc_run_105_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_26_3 : PLift (rest 105 26 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_26_3 : rest 105 26 38 = true := vizMemCalc_run_105_26_3.down
theorem row_105_26 : Rows 105 26 27 := single (bind run_105_26_0 (bind run_105_26_1 (bind run_105_26_2 run_105_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_40 : PLift (many 109 40 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_40 : many 109 40 2 = true := vizMemCalc_run_109_40.down
theorem row_109_40 : Rows 109 40 42 := block run_109_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_12 : PLift (many 113 12 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_12 : many 113 12 5 = true := vizMemCalc_run_113_12.down
theorem row_113_12 : Rows 113 12 17 := block run_113_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_71_0 : PLift (cut 118 71 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_71_0 : cut 118 71 0 5 = true := vizMemCalc_run_118_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_71_1 : PLift (cut 118 71 5 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_71_1 : cut 118 71 5 8 = true := vizMemCalc_run_118_71_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_71_2 : PLift (rest 118 71 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_71_2 : rest 118 71 13 = true := vizMemCalc_run_118_71_2.down
theorem row_118_71 : Rows 118 71 72 := single (bind run_118_71_0 (bind run_118_71_1 run_118_71_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_84_0 : PLift (cut 118 84 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_84_0 : cut 118 84 0 10 = true := vizMemCalc_run_118_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_84_1 : PLift (rest 118 84 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_84_1 : rest 118 84 10 = true := vizMemCalc_run_118_84_1.down
theorem row_118_84 : Rows 118 84 85 := single (bind run_118_84_0 run_118_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_93_0 : PLift (rest 118 93 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_93_0 : rest 118 93 0 = true := vizMemCalc_run_118_93_0.down
theorem row_118_93 : Rows 118 93 94 := single run_118_93_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_4_0 : PLift (cut 122 4 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_4_0 : cut 122 4 0 3 = true := vizMemCalc_run_122_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_4_1 : PLift (cut 122 4 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_4_1 : cut 122 4 3 3 = true := vizMemCalc_run_122_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_4_2 : PLift (cut 122 4 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_4_2 : cut 122 4 6 4 = true := vizMemCalc_run_122_4_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_4_3 : PLift (rest 122 4 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_4_3 : rest 122 4 10 = true := vizMemCalc_run_122_4_3.down
theorem row_122_4 : Rows 122 4 5 := single (bind run_122_4_0 (bind run_122_4_1 (bind run_122_4_2 run_122_4_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_56_0 : PLift (rest 124 56 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_56_0 : rest 124 56 0 = true := vizMemCalc_run_124_56_0.down
theorem row_124_56 : Rows 124 56 57 := single run_124_56_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_74_0 : PLift (cut 125 74 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_74_0 : cut 125 74 0 18 = true := vizMemCalc_run_125_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_74_1 : PLift (rest 125 74 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_74_1 : rest 125 74 18 = true := vizMemCalc_run_125_74_1.down
theorem row_125_74 : Rows 125 74 75 := single (bind run_125_74_0 run_125_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_110_0 : PLift (rest 125 110 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_110_0 : rest 125 110 0 = true := vizMemCalc_run_125_110_0.down
theorem row_125_110 : Rows 125 110 111 := single run_125_110_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_23_0 : PLift (cut 129 23 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_23_0 : cut 129 23 0 11 = true := vizMemCalc_run_129_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_23_1 : PLift (cut 129 23 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_23_1 : cut 129 23 11 6 = true := vizMemCalc_run_129_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_23_2 : PLift (rest 129 23 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_23_2 : rest 129 23 17 = true := vizMemCalc_run_129_23_2.down
theorem row_129_23 : Rows 129 23 24 := single (bind run_129_23_0 (bind run_129_23_1 run_129_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_92_0 : PLift (cut 129 92 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_92_0 : cut 129 92 0 8 = true := vizMemCalc_run_129_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_92_1 : PLift (cut 129 92 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_92_1 : cut 129 92 8 4 = true := vizMemCalc_run_129_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_92_2 : PLift (cut 129 92 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_92_2 : cut 129 92 12 8 = true := vizMemCalc_run_129_92_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_92_3 : PLift (cut 129 92 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_92_3 : cut 129 92 20 5 = true := vizMemCalc_run_129_92_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_92_4 : PLift (rest 129 92 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_92_4 : rest 129 92 25 = true := vizMemCalc_run_129_92_4.down
theorem row_129_92 : Rows 129 92 93 := single (bind run_129_92_0 (bind run_129_92_1 (bind run_129_92_2 (bind run_129_92_3 run_129_92_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_116_0 : PLift (rest 129 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_116_0 : rest 129 116 0 = true := vizMemCalc_run_129_116_0.down
theorem row_129_116 : Rows 129 116 117 := single run_129_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_124_0 : PLift (cut 129 124 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_124_0 : cut 129 124 0 10 = true := vizMemCalc_run_129_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_124_1 : PLift (rest 129 124 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_124_1 : rest 129 124 10 = true := vizMemCalc_run_129_124_1.down
theorem row_129_124 : Rows 129 124 125 := single (bind run_129_124_0 run_129_124_1)


end KTen.SupportBatch
