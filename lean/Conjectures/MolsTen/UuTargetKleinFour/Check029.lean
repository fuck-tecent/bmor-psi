import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_38_0 : PLift (cut 27 38 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_38_0 : cut 27 38 0 13 = true := vizMemCalc_run_27_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_38_1 : PLift (cut 27 38 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_38_1 : cut 27 38 13 10 = true := vizMemCalc_run_27_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_38_2 : PLift (rest 27 38 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_38_2 : rest 27 38 23 = true := vizMemCalc_run_27_38_2.down
theorem row_27_38 : Rows 27 38 39 := single (bind run_27_38_0 (bind run_27_38_1 run_27_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_39_0 : PLift (many 39 0 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_39_0 : many 39 0 5 = true := vizMemCalc_run_39_0.down
theorem row_39_0 : Rows 39 0 5 := block run_39_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_63 : PLift (many 45 63 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_63 : many 45 63 2 = true := vizMemCalc_run_45_63.down
theorem row_45_63 : Rows 45 63 65 := block run_45_63

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_23_0 : PLift (cut 46 23 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_23_0 : cut 46 23 0 22 = true := vizMemCalc_run_46_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_23_1 : PLift (rest 46 23 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_23_1 : rest 46 23 22 = true := vizMemCalc_run_46_23_1.down
theorem row_46_23 : Rows 46 23 24 := single (bind run_46_23_0 run_46_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_82_0 : PLift (cut 46 82 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_82_0 : cut 46 82 0 17 = true := vizMemCalc_run_46_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_82_1 : PLift (cut 46 82 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_82_1 : cut 46 82 17 3 = true := vizMemCalc_run_46_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_82_2 : PLift (rest 46 82 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_82_2 : rest 46 82 20 = true := vizMemCalc_run_46_82_2.down
theorem row_46_82 : Rows 46 82 83 := single (bind run_46_82_0 (bind run_46_82_1 run_46_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_57_0 : PLift (cut 47 57 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_57_0 : cut 47 57 0 13 = true := vizMemCalc_run_47_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_57_1 : PLift (cut 47 57 13 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_57_1 : cut 47 57 13 15 = true := vizMemCalc_run_47_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_57_2 : PLift (rest 47 57 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_57_2 : rest 47 57 28 = true := vizMemCalc_run_47_57_2.down
theorem row_47_57 : Rows 47 57 58 := single (bind run_47_57_0 (bind run_47_57_1 run_47_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_104_0 : PLift (rest 47 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_104_0 : rest 47 104 0 = true := vizMemCalc_run_47_104_0.down
theorem row_47_104 : Rows 47 104 105 := single run_47_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_30_0 : PLift (cut 48 30 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_30_0 : cut 48 30 0 35 = true := vizMemCalc_run_48_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_30_1 : PLift (rest 48 30 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_30_1 : rest 48 30 35 = true := vizMemCalc_run_48_30_1.down
theorem row_48_30 : Rows 48 30 31 := single (bind run_48_30_0 run_48_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_78_0 : PLift (cut 49 78 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_78_0 : cut 49 78 0 17 = true := vizMemCalc_run_49_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_78_1 : PLift (rest 49 78 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_78_1 : rest 49 78 17 = true := vizMemCalc_run_49_78_1.down
theorem row_49_78 : Rows 49 78 79 := single (bind run_49_78_0 run_49_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_89_0 : PLift (cut 49 89 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_89_0 : cut 49 89 0 8 = true := vizMemCalc_run_49_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_89_1 : PLift (cut 49 89 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_89_1 : cut 49 89 8 4 = true := vizMemCalc_run_49_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_89_2 : PLift (cut 49 89 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_89_2 : cut 49 89 12 5 = true := vizMemCalc_run_49_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_89_3 : PLift (cut 49 89 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_89_3 : cut 49 89 17 6 = true := vizMemCalc_run_49_89_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_89_4 : PLift (cut 49 89 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_89_4 : cut 49 89 23 4 = true := vizMemCalc_run_49_89_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_89_5 : PLift (rest 49 89 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_89_5 : rest 49 89 27 = true := vizMemCalc_run_49_89_5.down
theorem row_49_89 : Rows 49 89 90 := single (bind run_49_89_0 (bind run_49_89_1 (bind run_49_89_2 (bind run_49_89_3 (bind run_49_89_4 run_49_89_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_1_0 : PLift (cut 50 1 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_1_0 : cut 50 1 0 23 = true := vizMemCalc_run_50_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_1_1 : PLift (rest 50 1 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_1_1 : rest 50 1 23 = true := vizMemCalc_run_50_1_1.down
theorem row_50_1 : Rows 50 1 2 := single (bind run_50_1_0 run_50_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_34_0 : PLift (rest 50 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_34_0 : rest 50 34 0 = true := vizMemCalc_run_50_34_0.down
theorem row_50_34 : Rows 50 34 35 := single run_50_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_65_0 : PLift (cut 50 65 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_65_0 : cut 50 65 0 18 = true := vizMemCalc_run_50_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_65_1 : PLift (rest 50 65 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_65_1 : rest 50 65 18 = true := vizMemCalc_run_50_65_1.down
theorem row_50_65 : Rows 50 65 66 := single (bind run_50_65_0 run_50_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_113_0 : PLift (rest 52 113 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_113_0 : rest 52 113 0 = true := vizMemCalc_run_52_113_0.down
theorem row_52_113 : Rows 52 113 114 := single run_52_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_121_0 : PLift (cut 52 121 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_121_0 : cut 52 121 0 6 = true := vizMemCalc_run_52_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_121_1 : PLift (rest 52 121 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_121_1 : rest 52 121 6 = true := vizMemCalc_run_52_121_1.down
theorem row_52_121 : Rows 52 121 122 := single (bind run_52_121_0 run_52_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_54_0 : PLift (cut 55 54 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_54_0 : cut 55 54 0 31 = true := vizMemCalc_run_55_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_54_1 : PLift (rest 55 54 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_54_1 : rest 55 54 31 = true := vizMemCalc_run_55_54_1.down
theorem row_55_54 : Rows 55 54 55 := single (bind run_55_54_0 run_55_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_121_0 : PLift (cut 59 121 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_121_0 : cut 59 121 0 12 = true := vizMemCalc_run_59_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_121_1 : PLift (rest 59 121 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_121_1 : rest 59 121 12 = true := vizMemCalc_run_59_121_1.down
theorem row_59_121 : Rows 59 121 122 := single (bind run_59_121_0 run_59_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_24 : PLift (many 60 24 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_24 : many 60 24 5 = true := vizMemCalc_run_60_24.down
theorem row_60_24 : Rows 60 24 29 := block run_60_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_21_0 : PLift (rest 62 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_21_0 : rest 62 21 0 = true := vizMemCalc_run_62_21_0.down
theorem row_62_21 : Rows 62 21 22 := single run_62_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_40_0 : PLift (cut 63 40 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_40_0 : cut 63 40 0 9 = true := vizMemCalc_run_63_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_40_1 : PLift (rest 63 40 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_40_1 : rest 63 40 9 = true := vizMemCalc_run_63_40_1.down
theorem row_63_40 : Rows 63 40 41 := single (bind run_63_40_0 run_63_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_42 : PLift (many 63 42 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_42 : many 63 42 2 = true := vizMemCalc_run_63_42.down
theorem row_63_42 : Rows 63 42 44 := block run_63_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_20_0 : PLift (rest 65 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_65_20_0 : rest 65 20 0 = true := vizMemCalc_run_65_20_0.down
theorem row_65_20 : Rows 65 20 21 := single run_65_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_7 : PLift (many 69 7 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_7 : many 69 7 2 = true := vizMemCalc_run_69_7.down
theorem row_69_7 : Rows 69 7 9 := block run_69_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_42_0 : PLift (rest 69 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_42_0 : rest 69 42 0 = true := vizMemCalc_run_69_42_0.down
theorem row_69_42 : Rows 69 42 43 := single run_69_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_21_0 : PLift (cut 70 21 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_21_0 : cut 70 21 0 13 = true := vizMemCalc_run_70_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_21_1 : PLift (cut 70 21 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_21_1 : cut 70 21 13 10 = true := vizMemCalc_run_70_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_21_2 : PLift (rest 70 21 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_21_2 : rest 70 21 23 = true := vizMemCalc_run_70_21_2.down
theorem row_70_21 : Rows 70 21 22 := single (bind run_70_21_0 (bind run_70_21_1 run_70_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_28_0 : PLift (cut 71 28 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_28_0 : cut 71 28 0 11 = true := vizMemCalc_run_71_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_28_1 : PLift (cut 71 28 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_28_1 : cut 71 28 11 7 = true := vizMemCalc_run_71_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_28_2 : PLift (cut 71 28 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_28_2 : cut 71 28 18 6 = true := vizMemCalc_run_71_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_28_3 : PLift (cut 71 28 24 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_28_3 : cut 71 28 24 10 = true := vizMemCalc_run_71_28_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_28_4 : PLift (rest 71 28 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_28_4 : rest 71 28 34 = true := vizMemCalc_run_71_28_4.down
theorem row_71_28 : Rows 71 28 29 := single (bind run_71_28_0 (bind run_71_28_1 (bind run_71_28_2 (bind run_71_28_3 run_71_28_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_74_0 : PLift (rest 71 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_74_0 : rest 71 74 0 = true := vizMemCalc_run_71_74_0.down
theorem row_71_74 : Rows 71 74 75 := single run_71_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_8_0 : PLift (cut 72 8 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_8_0 : cut 72 8 0 15 = true := vizMemCalc_run_72_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_8_1 : PLift (cut 72 8 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_8_1 : cut 72 8 15 10 = true := vizMemCalc_run_72_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_8_2 : PLift (rest 72 8 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_8_2 : rest 72 8 25 = true := vizMemCalc_run_72_8_2.down
theorem row_72_8 : Rows 72 8 9 := single (bind run_72_8_0 (bind run_72_8_1 run_72_8_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_42_0 : PLift (cut 72 42 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_42_0 : cut 72 42 0 18 = true := vizMemCalc_run_72_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_42_1 : PLift (cut 72 42 18 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_42_1 : cut 72 42 18 16 = true := vizMemCalc_run_72_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_42_2 : PLift (rest 72 42 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_42_2 : rest 72 42 34 = true := vizMemCalc_run_72_42_2.down
theorem row_72_42 : Rows 72 42 43 := single (bind run_72_42_0 (bind run_72_42_1 run_72_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_116_0 : PLift (rest 72 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_116_0 : rest 72 116 0 = true := vizMemCalc_run_72_116_0.down
theorem row_72_116 : Rows 72 116 117 := single run_72_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_40_0 : PLift (cut 73 40 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_40_0 : cut 73 40 0 35 = true := vizMemCalc_run_73_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_40_1 : PLift (rest 73 40 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_40_1 : rest 73 40 35 = true := vizMemCalc_run_73_40_1.down
theorem row_73_40 : Rows 73 40 41 := single (bind run_73_40_0 run_73_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_26_0 : PLift (cut 74 26 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_26_0 : cut 74 26 0 22 = true := vizMemCalc_run_74_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_26_1 : PLift (cut 74 26 22 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_26_1 : cut 74 26 22 20 = true := vizMemCalc_run_74_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_26_2 : PLift (rest 74 26 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_26_2 : rest 74 26 42 = true := vizMemCalc_run_74_26_2.down
theorem row_74_26 : Rows 74 26 27 := single (bind run_74_26_0 (bind run_74_26_1 run_74_26_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_77_0 : PLift (cut 74 77 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_77_0 : cut 74 77 0 7 = true := vizMemCalc_run_74_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_77_1 : PLift (cut 74 77 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_77_1 : cut 74 77 7 10 = true := vizMemCalc_run_74_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_77_2 : PLift (cut 74 77 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_77_2 : cut 74 77 17 5 = true := vizMemCalc_run_74_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_77_3 : PLift (rest 74 77 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_77_3 : rest 74 77 22 = true := vizMemCalc_run_74_77_3.down
theorem row_74_77 : Rows 74 77 78 := single (bind run_74_77_0 (bind run_74_77_1 (bind run_74_77_2 run_74_77_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_22_0 : PLift (cut 75 22 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_22_0 : cut 75 22 0 26 = true := vizMemCalc_run_75_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_22_1 : PLift (rest 75 22 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_22_1 : rest 75 22 26 = true := vizMemCalc_run_75_22_1.down
theorem row_75_22 : Rows 75 22 23 := single (bind run_75_22_0 run_75_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_114_0 : PLift (rest 75 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_114_0 : rest 75 114 0 = true := vizMemCalc_run_75_114_0.down
theorem row_75_114 : Rows 75 114 115 := single run_75_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_14_0 : PLift (rest 76 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_14_0 : rest 76 14 0 = true := vizMemCalc_run_76_14_0.down
theorem row_76_14 : Rows 76 14 15 := single run_76_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_14_0 : PLift (rest 79 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_14_0 : rest 79 14 0 = true := vizMemCalc_run_79_14_0.down
theorem row_79_14 : Rows 79 14 15 := single run_79_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_24_0 : PLift (cut 79 24 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_24_0 : cut 79 24 0 10 = true := vizMemCalc_run_79_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_24_1 : PLift (cut 79 24 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_24_1 : cut 79 24 10 4 = true := vizMemCalc_run_79_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_24_2 : PLift (rest 79 24 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_24_2 : rest 79 24 14 = true := vizMemCalc_run_79_24_2.down
theorem row_79_24 : Rows 79 24 25 := single (bind run_79_24_0 (bind run_79_24_1 run_79_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_24_0 : PLift (cut 80 24 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_24_0 : cut 80 24 0 13 = true := vizMemCalc_run_80_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_24_1 : PLift (cut 80 24 13 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_24_1 : cut 80 24 13 2 = true := vizMemCalc_run_80_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_24_2 : PLift (cut 80 24 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_24_2 : cut 80 24 15 6 = true := vizMemCalc_run_80_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_24_3 : PLift (cut 80 24 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_24_3 : cut 80 24 21 12 = true := vizMemCalc_run_80_24_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_24_4 : PLift (rest 80 24 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_24_4 : rest 80 24 33 = true := vizMemCalc_run_80_24_4.down
theorem row_80_24 : Rows 80 24 25 := single (bind run_80_24_0 (bind run_80_24_1 (bind run_80_24_2 (bind run_80_24_3 run_80_24_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_99_0 : PLift (rest 80 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_99_0 : rest 80 99 0 = true := vizMemCalc_run_80_99_0.down
theorem row_80_99 : Rows 80 99 100 := single run_80_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_14_0 : PLift (cut 81 14 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_14_0 : cut 81 14 0 10 = true := vizMemCalc_run_81_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_14_1 : PLift (rest 81 14 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_14_1 : rest 81 14 10 = true := vizMemCalc_run_81_14_1.down
theorem row_81_14 : Rows 81 14 15 := single (bind run_81_14_0 run_81_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_50_0 : PLift (cut 84 50 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_50_0 : cut 84 50 0 20 = true := vizMemCalc_run_84_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_50_1 : PLift (cut 84 50 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_50_1 : cut 84 50 20 14 = true := vizMemCalc_run_84_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_50_2 : PLift (rest 84 50 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_50_2 : rest 84 50 34 = true := vizMemCalc_run_84_50_2.down
theorem row_84_50 : Rows 84 50 51 := single (bind run_84_50_0 (bind run_84_50_1 run_84_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_57_0 : PLift (cut 84 57 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_57_0 : cut 84 57 0 14 = true := vizMemCalc_run_84_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_57_1 : PLift (cut 84 57 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_57_1 : cut 84 57 14 4 = true := vizMemCalc_run_84_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_57_2 : PLift (cut 84 57 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_57_2 : cut 84 57 18 2 = true := vizMemCalc_run_84_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_57_3 : PLift (cut 84 57 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_57_3 : cut 84 57 20 4 = true := vizMemCalc_run_84_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_57_4 : PLift (rest 84 57 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_57_4 : rest 84 57 24 = true := vizMemCalc_run_84_57_4.down
theorem row_84_57 : Rows 84 57 58 := single (bind run_84_57_0 (bind run_84_57_1 (bind run_84_57_2 (bind run_84_57_3 run_84_57_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_78_0 : PLift (cut 86 78 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_78_0 : cut 86 78 0 8 = true := vizMemCalc_run_86_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_78_1 : PLift (rest 86 78 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_78_1 : rest 86 78 8 = true := vizMemCalc_run_86_78_1.down
theorem row_86_78 : Rows 86 78 79 := single (bind run_86_78_0 run_86_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_62_0 : PLift (cut 87 62 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_62_0 : cut 87 62 0 20 = true := vizMemCalc_run_87_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_62_1 : PLift (cut 87 62 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_62_1 : cut 87 62 20 13 = true := vizMemCalc_run_87_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_62_2 : PLift (cut 87 62 33 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_62_2 : cut 87 62 33 6 = true := vizMemCalc_run_87_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_62_3 : PLift (rest 87 62 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_62_3 : rest 87 62 39 = true := vizMemCalc_run_87_62_3.down
theorem row_87_62 : Rows 87 62 63 := single (bind run_87_62_0 (bind run_87_62_1 (bind run_87_62_2 run_87_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_64_0 : PLift (rest 87 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_64_0 : rest 87 64 0 = true := vizMemCalc_run_87_64_0.down
theorem row_87_64 : Rows 87 64 65 := single run_87_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_79_0 : PLift (rest 87 79 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_79_0 : rest 87 79 0 = true := vizMemCalc_run_87_79_0.down
theorem row_87_79 : Rows 87 79 80 := single run_87_79_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_1_0 : PLift (rest 88 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_1_0 : rest 88 1 0 = true := vizMemCalc_run_88_1_0.down
theorem row_88_1 : Rows 88 1 2 := single run_88_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_33_0 : PLift (cut 88 33 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_33_0 : cut 88 33 0 29 = true := vizMemCalc_run_88_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_33_1 : PLift (cut 88 33 29 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_33_1 : cut 88 33 29 19 = true := vizMemCalc_run_88_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_33_2 : PLift (rest 88 33 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_33_2 : rest 88 33 48 = true := vizMemCalc_run_88_33_2.down
theorem row_88_33 : Rows 88 33 34 := single (bind run_88_33_0 (bind run_88_33_1 run_88_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_73_0 : PLift (rest 88 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_73_0 : rest 88 73 0 = true := vizMemCalc_run_88_73_0.down
theorem row_88_73 : Rows 88 73 74 := single run_88_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_16_0 : PLift (rest 93 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_16_0 : rest 93 16 0 = true := vizMemCalc_run_93_16_0.down
theorem row_93_16 : Rows 93 16 17 := single run_93_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_19_0 : PLift (cut 97 19 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_19_0 : cut 97 19 0 6 = true := vizMemCalc_run_97_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_19_1 : PLift (cut 97 19 6 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_19_1 : cut 97 19 6 10 = true := vizMemCalc_run_97_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_19_2 : PLift (rest 97 19 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_19_2 : rest 97 19 16 = true := vizMemCalc_run_97_19_2.down
theorem row_97_19 : Rows 97 19 20 := single (bind run_97_19_0 (bind run_97_19_1 run_97_19_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_85_0 : PLift (cut 97 85 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_85_0 : cut 97 85 0 16 = true := vizMemCalc_run_97_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_85_1 : PLift (rest 97 85 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_85_1 : rest 97 85 16 = true := vizMemCalc_run_97_85_1.down
theorem row_97_85 : Rows 97 85 86 := single (bind run_97_85_0 run_97_85_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_41_0 : PLift (cut 98 41 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_41_0 : cut 98 41 0 14 = true := vizMemCalc_run_98_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_41_1 : PLift (cut 98 41 14 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_41_1 : cut 98 41 14 29 = true := vizMemCalc_run_98_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_41_2 : PLift (rest 98 41 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_41_2 : rest 98 41 43 = true := vizMemCalc_run_98_41_2.down
theorem row_98_41 : Rows 98 41 42 := single (bind run_98_41_0 (bind run_98_41_1 run_98_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_43_0 : PLift (cut 101 43 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_43_0 : cut 101 43 0 23 = true := vizMemCalc_run_101_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_43_1 : PLift (rest 101 43 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_43_1 : rest 101 43 23 = true := vizMemCalc_run_101_43_1.down
theorem row_101_43 : Rows 101 43 44 := single (bind run_101_43_0 run_101_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_95 : PLift (many 102 95 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_102_95 : many 102 95 2 = true := vizMemCalc_run_102_95.down
theorem row_102_95 : Rows 102 95 97 := block run_102_95

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_110_0 : PLift (cut 102 110 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_110_0 : cut 102 110 0 8 = true := vizMemCalc_run_102_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_110_1 : PLift (rest 102 110 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_110_1 : rest 102 110 8 = true := vizMemCalc_run_102_110_1.down
theorem row_102_110 : Rows 102 110 111 := single (bind run_102_110_0 run_102_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_46_0 : PLift (rest 103 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_46_0 : rest 103 46 0 = true := vizMemCalc_run_103_46_0.down
theorem row_103_46 : Rows 103 46 47 := single run_103_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_55_0 : PLift (cut 103 55 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_55_0 : cut 103 55 0 17 = true := vizMemCalc_run_103_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_55_1 : PLift (rest 103 55 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_55_1 : rest 103 55 17 = true := vizMemCalc_run_103_55_1.down
theorem row_103_55 : Rows 103 55 56 := single (bind run_103_55_0 run_103_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_64_0 : PLift (rest 103 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_64_0 : rest 103 64 0 = true := vizMemCalc_run_103_64_0.down
theorem row_103_64 : Rows 103 64 65 := single run_103_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_97_0 : PLift (cut 103 97 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_97_0 : cut 103 97 0 3 = true := vizMemCalc_run_103_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_97_1 : PLift (cut 103 97 3 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_97_1 : cut 103 97 3 4 = true := vizMemCalc_run_103_97_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_97_2 : PLift (cut 103 97 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_97_2 : cut 103 97 7 1 = true := vizMemCalc_run_103_97_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_97_3 : PLift (rest 103 97 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_97_3 : rest 103 97 8 = true := vizMemCalc_run_103_97_3.down
theorem row_103_97 : Rows 103 97 98 := single (bind run_103_97_0 (bind run_103_97_1 (bind run_103_97_2 run_103_97_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_33_0 : PLift (cut 105 33 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_33_0 : cut 105 33 0 16 = true := vizMemCalc_run_105_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_33_1 : PLift (cut 105 33 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_33_1 : cut 105 33 16 7 = true := vizMemCalc_run_105_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_33_2 : PLift (cut 105 33 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_33_2 : cut 105 33 23 4 = true := vizMemCalc_run_105_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_33_3 : PLift (cut 105 33 27 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_33_3 : cut 105 33 27 9 = true := vizMemCalc_run_105_33_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_33_4 : PLift (rest 105 33 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_33_4 : rest 105 33 36 = true := vizMemCalc_run_105_33_4.down
theorem row_105_33 : Rows 105 33 34 := single (bind run_105_33_0 (bind run_105_33_1 (bind run_105_33_2 (bind run_105_33_3 run_105_33_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_0 : PLift (cut 105 56 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_0 : cut 105 56 0 1 = true := vizMemCalc_run_105_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_1 : PLift (cut 105 56 1 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_1 : cut 105 56 1 5 = true := vizMemCalc_run_105_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_2 : PLift (cut 105 56 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_2 : cut 105 56 6 3 = true := vizMemCalc_run_105_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_3 : PLift (cut 105 56 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_3 : cut 105 56 9 1 = true := vizMemCalc_run_105_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_4 : PLift (cut 105 56 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_4 : cut 105 56 10 3 = true := vizMemCalc_run_105_56_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_5 : PLift (cut 105 56 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_5 : cut 105 56 13 14 = true := vizMemCalc_run_105_56_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_6 : PLift (cut 105 56 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_6 : cut 105 56 27 8 = true := vizMemCalc_run_105_56_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_7 : PLift (cut 105 56 35 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_56_7 : cut 105 56 35 1 = true := vizMemCalc_run_105_56_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_56_8 : PLift (rest 105 56 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_56_8 : rest 105 56 36 = true := vizMemCalc_run_105_56_8.down
theorem row_105_56 : Rows 105 56 57 := single (bind run_105_56_0 (bind run_105_56_1 (bind run_105_56_2 (bind run_105_56_3 (bind run_105_56_4 (bind run_105_56_5 (bind run_105_56_6 (bind run_105_56_7 run_105_56_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_3_0 : PLift (cut 109 3 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_3_0 : cut 109 3 0 11 = true := vizMemCalc_run_109_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_3_1 : PLift (rest 109 3 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_3_1 : rest 109 3 11 = true := vizMemCalc_run_109_3_1.down
theorem row_109_3 : Rows 109 3 4 := single (bind run_109_3_0 run_109_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_5_0 : PLift (rest 109 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_5_0 : rest 109 5 0 = true := vizMemCalc_run_109_5_0.down
theorem row_109_5 : Rows 109 5 6 := single run_109_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_33_0 : PLift (rest 113 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_33_0 : rest 113 33 0 = true := vizMemCalc_run_113_33_0.down
theorem row_113_33 : Rows 113 33 34 := single run_113_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_20_0 : PLift (cut 119 20 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_20_0 : cut 119 20 0 3 = true := vizMemCalc_run_119_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_20_1 : PLift (cut 119 20 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_20_1 : cut 119 20 3 3 = true := vizMemCalc_run_119_20_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_20_2 : PLift (cut 119 20 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_20_2 : cut 119 20 6 6 = true := vizMemCalc_run_119_20_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_20_3 : PLift (cut 119 20 12 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_20_3 : cut 119 20 12 2 = true := vizMemCalc_run_119_20_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_20_4 : PLift (cut 119 20 14 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_20_4 : cut 119 20 14 2 = true := vizMemCalc_run_119_20_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_20_5 : PLift (cut 119 20 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_20_5 : cut 119 20 16 11 = true := vizMemCalc_run_119_20_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_20_6 : PLift (rest 119 20 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_20_6 : rest 119 20 27 = true := vizMemCalc_run_119_20_6.down
theorem row_119_20 : Rows 119 20 21 := single (bind run_119_20_0 (bind run_119_20_1 (bind run_119_20_2 (bind run_119_20_3 (bind run_119_20_4 (bind run_119_20_5 run_119_20_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_39_0 : PLift (cut 119 39 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_39_0 : cut 119 39 0 21 = true := vizMemCalc_run_119_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_39_1 : PLift (cut 119 39 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_39_1 : cut 119 39 21 8 = true := vizMemCalc_run_119_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_39_2 : PLift (cut 119 39 29 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_39_2 : cut 119 39 29 10 = true := vizMemCalc_run_119_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_39_3 : PLift (rest 119 39 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_39_3 : rest 119 39 39 = true := vizMemCalc_run_119_39_3.down
theorem row_119_39 : Rows 119 39 40 := single (bind run_119_39_0 (bind run_119_39_1 (bind run_119_39_2 run_119_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_23_0 : PLift (rest 121 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_23_0 : rest 121 23 0 = true := vizMemCalc_run_121_23_0.down
theorem row_121_23 : Rows 121 23 24 := single run_121_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_58 : PLift (many 124 58 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_58 : many 124 58 2 = true := vizMemCalc_run_124_58.down
theorem row_124_58 : Rows 124 58 60 := block run_124_58

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_17_0 : PLift (rest 125 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_17_0 : rest 125 17 0 = true := vizMemCalc_run_125_17_0.down
theorem row_125_17 : Rows 125 17 18 := single run_125_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_24_0 : PLift (cut 125 24 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_24_0 : cut 125 24 0 23 = true := vizMemCalc_run_125_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_24_1 : PLift (cut 125 24 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_24_1 : cut 125 24 23 15 = true := vizMemCalc_run_125_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_24_2 : PLift (rest 125 24 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_24_2 : rest 125 24 38 = true := vizMemCalc_run_125_24_2.down
theorem row_125_24 : Rows 125 24 25 := single (bind run_125_24_0 (bind run_125_24_1 run_125_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_68_0 : PLift (rest 125 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_68_0 : rest 125 68 0 = true := vizMemCalc_run_125_68_0.down
theorem row_125_68 : Rows 125 68 69 := single run_125_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_79_0 : PLift (cut 125 79 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_79_0 : cut 125 79 0 11 = true := vizMemCalc_run_125_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_79_1 : PLift (cut 125 79 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_79_1 : cut 125 79 11 8 = true := vizMemCalc_run_125_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_79_2 : PLift (rest 125 79 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_79_2 : rest 125 79 19 = true := vizMemCalc_run_125_79_2.down
theorem row_125_79 : Rows 125 79 80 := single (bind run_125_79_0 (bind run_125_79_1 run_125_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_89_0 : PLift (cut 125 89 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_89_0 : cut 125 89 0 8 = true := vizMemCalc_run_125_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_89_1 : PLift (cut 125 89 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_89_1 : cut 125 89 8 6 = true := vizMemCalc_run_125_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_89_2 : PLift (cut 125 89 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_89_2 : cut 125 89 14 7 = true := vizMemCalc_run_125_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_89_3 : PLift (rest 125 89 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_89_3 : rest 125 89 21 = true := vizMemCalc_run_125_89_3.down
theorem row_125_89 : Rows 125 89 90 := single (bind run_125_89_0 (bind run_125_89_1 (bind run_125_89_2 run_125_89_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_109_0 : PLift (cut 125 109 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_109_0 : cut 125 109 0 11 = true := vizMemCalc_run_125_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_109_1 : PLift (rest 125 109 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_109_1 : rest 125 109 11 = true := vizMemCalc_run_125_109_1.down
theorem row_125_109 : Rows 125 109 110 := single (bind run_125_109_0 run_125_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_20_0 : PLift (rest 126 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_20_0 : rest 126 20 0 = true := vizMemCalc_run_126_20_0.down
theorem row_126_20 : Rows 126 20 21 := single run_126_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_75_0 : PLift (cut 129 75 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_75_0 : cut 129 75 0 14 = true := vizMemCalc_run_129_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_75_1 : PLift (rest 129 75 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_75_1 : rest 129 75 14 = true := vizMemCalc_run_129_75_1.down
theorem row_129_75 : Rows 129 75 76 := single (bind run_129_75_0 run_129_75_1)


end KTen.SupportBatch
