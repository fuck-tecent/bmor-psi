import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_15_0 : PLift (many 15 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_15_0 : many 15 0 2 = true := vizMemCalc_run_15_0.down
theorem row_15_0 : Rows 15 0 2 := block run_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_50 : PLift (many 23 50 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_50 : many 23 50 2 = true := vizMemCalc_run_23_50.down
theorem row_23_50 : Rows 23 50 52 := block run_23_50

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_32 : PLift (many 25 32 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_32 : many 25 32 8 = true := vizMemCalc_run_25_32.down
theorem row_25_32 : Rows 25 32 40 := block run_25_32

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_35 : PLift (many 28 35 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_35 : many 28 35 3 = true := vizMemCalc_run_28_35.down
theorem row_28_35 : Rows 28 35 38 := block run_28_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_29_0 : PLift (rest 36 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_29_0 : rest 36 29 0 = true := vizMemCalc_run_36_29_0.down
theorem row_36_29 : Rows 36 29 30 := single run_36_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_31_0 : PLift (cut 36 31 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_31_0 : cut 36 31 0 15 = true := vizMemCalc_run_36_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_31_1 : PLift (rest 36 31 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_31_1 : rest 36 31 15 = true := vizMemCalc_run_36_31_1.down
theorem row_36_31 : Rows 36 31 32 := single (bind run_36_31_0 run_36_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_41_0 : PLift (rest 45 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_41_0 : rest 45 41 0 = true := vizMemCalc_run_45_41_0.down
theorem row_45_41 : Rows 45 41 42 := single run_45_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_81_0 : PLift (cut 47 81 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_81_0 : cut 47 81 0 9 = true := vizMemCalc_run_47_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_81_1 : PLift (cut 47 81 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_81_1 : cut 47 81 9 9 = true := vizMemCalc_run_47_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_81_2 : PLift (rest 47 81 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_81_2 : rest 47 81 18 = true := vizMemCalc_run_47_81_2.down
theorem row_47_81 : Rows 47 81 82 := single (bind run_47_81_0 (bind run_47_81_1 run_47_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_96_0 : PLift (cut 49 96 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_96_0 : cut 49 96 0 4 = true := vizMemCalc_run_49_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_96_1 : PLift (rest 49 96 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_96_1 : rest 49 96 4 = true := vizMemCalc_run_49_96_1.down
theorem row_49_96 : Rows 49 96 97 := single (bind run_49_96_0 run_49_96_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_28_0 : PLift (cut 50 28 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_28_0 : cut 50 28 0 8 = true := vizMemCalc_run_50_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_28_1 : PLift (cut 50 28 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_28_1 : cut 50 28 8 5 = true := vizMemCalc_run_50_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_28_2 : PLift (cut 50 28 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_28_2 : cut 50 28 13 14 = true := vizMemCalc_run_50_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_28_3 : PLift (rest 50 28 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_28_3 : rest 50 28 27 = true := vizMemCalc_run_50_28_3.down
theorem row_50_28 : Rows 50 28 29 := single (bind run_50_28_0 (bind run_50_28_1 (bind run_50_28_2 run_50_28_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_31_0 : PLift (cut 50 31 0 43 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_31_0 : cut 50 31 0 43 = true := vizMemCalc_run_50_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_31_1 : PLift (rest 50 31 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_31_1 : rest 50 31 43 = true := vizMemCalc_run_50_31_1.down
theorem row_50_31 : Rows 50 31 32 := single (bind run_50_31_0 run_50_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_46_0 : PLift (cut 50 46 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_46_0 : cut 50 46 0 27 = true := vizMemCalc_run_50_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_46_1 : PLift (rest 50 46 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_46_1 : rest 50 46 27 = true := vizMemCalc_run_50_46_1.down
theorem row_50_46 : Rows 50 46 47 := single (bind run_50_46_0 run_50_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_71_0 : PLift (rest 51 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_71_0 : rest 51 71 0 = true := vizMemCalc_run_51_71_0.down
theorem row_51_71 : Rows 51 71 72 := single run_51_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_95_0 : PLift (cut 52 95 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_95_0 : cut 52 95 0 5 = true := vizMemCalc_run_52_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_95_1 : PLift (cut 52 95 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_95_1 : cut 52 95 5 4 = true := vizMemCalc_run_52_95_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_95_2 : PLift (cut 52 95 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_95_2 : cut 52 95 9 2 = true := vizMemCalc_run_52_95_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_95_3 : PLift (cut 52 95 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_95_3 : cut 52 95 11 3 = true := vizMemCalc_run_52_95_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_95_4 : PLift (cut 52 95 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_95_4 : cut 52 95 14 6 = true := vizMemCalc_run_52_95_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_95_5 : PLift (rest 52 95 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_95_5 : rest 52 95 20 = true := vizMemCalc_run_52_95_5.down
theorem row_52_95 : Rows 52 95 96 := single (bind run_52_95_0 (bind run_52_95_1 (bind run_52_95_2 (bind run_52_95_3 (bind run_52_95_4 run_52_95_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_131_0 : PLift (rest 52 131 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_131_0 : rest 52 131 0 = true := vizMemCalc_run_52_131_0.down
theorem row_52_131 : Rows 52 131 132 := single run_52_131_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_40_0 : PLift (cut 55 40 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_40_0 : cut 55 40 0 28 = true := vizMemCalc_run_55_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_40_1 : PLift (rest 55 40 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_40_1 : rest 55 40 28 = true := vizMemCalc_run_55_40_1.down
theorem row_55_40 : Rows 55 40 41 := single (bind run_55_40_0 run_55_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_46_0 : PLift (cut 55 46 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_46_0 : cut 55 46 0 8 = true := vizMemCalc_run_55_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_46_1 : PLift (cut 55 46 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_46_1 : cut 55 46 8 7 = true := vizMemCalc_run_55_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_46_2 : PLift (cut 55 46 15 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_46_2 : cut 55 46 15 12 = true := vizMemCalc_run_55_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_46_3 : PLift (rest 55 46 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_46_3 : rest 55 46 27 = true := vizMemCalc_run_55_46_3.down
theorem row_55_46 : Rows 55 46 47 := single (bind run_55_46_0 (bind run_55_46_1 (bind run_55_46_2 run_55_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_37_0 : PLift (cut 58 37 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_37_0 : cut 58 37 0 13 = true := vizMemCalc_run_58_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_37_1 : PLift (cut 58 37 13 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_37_1 : cut 58 37 13 12 = true := vizMemCalc_run_58_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_37_2 : PLift (rest 58 37 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_37_2 : rest 58 37 25 = true := vizMemCalc_run_58_37_2.down
theorem row_58_37 : Rows 58 37 38 := single (bind run_58_37_0 (bind run_58_37_1 run_58_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_84_0 : PLift (cut 58 84 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_84_0 : cut 58 84 0 10 = true := vizMemCalc_run_58_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_84_1 : PLift (cut 58 84 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_84_1 : cut 58 84 10 10 = true := vizMemCalc_run_58_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_84_2 : PLift (rest 58 84 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_84_2 : rest 58 84 20 = true := vizMemCalc_run_58_84_2.down
theorem row_58_84 : Rows 58 84 85 := single (bind run_58_84_0 (bind run_58_84_1 run_58_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_53_0 : PLift (cut 63 53 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_53_0 : cut 63 53 0 8 = true := vizMemCalc_run_63_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_53_1 : PLift (rest 63 53 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_53_1 : rest 63 53 8 = true := vizMemCalc_run_63_53_1.down
theorem row_63_53 : Rows 63 53 54 := single (bind run_63_53_0 run_63_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_64_0 : PLift (cut 67 64 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_64_0 : cut 67 64 0 3 = true := vizMemCalc_run_67_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_64_1 : PLift (rest 67 64 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_64_1 : rest 67 64 3 = true := vizMemCalc_run_67_64_1.down
theorem row_67_64 : Rows 67 64 65 := single (bind run_67_64_0 run_67_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_26_0 : PLift (cut 69 26 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_26_0 : cut 69 26 0 17 = true := vizMemCalc_run_69_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_26_1 : PLift (cut 69 26 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_26_1 : cut 69 26 17 1 = true := vizMemCalc_run_69_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_26_2 : PLift (cut 69 26 18 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_26_2 : cut 69 26 18 9 = true := vizMemCalc_run_69_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_26_3 : PLift (rest 69 26 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_26_3 : rest 69 26 27 = true := vizMemCalc_run_69_26_3.down
theorem row_69_26 : Rows 69 26 27 := single (bind run_69_26_0 (bind run_69_26_1 (bind run_69_26_2 run_69_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_65 : PLift (many 69 65 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_65 : many 69 65 3 = true := vizMemCalc_run_69_65.down
theorem row_69_65 : Rows 69 65 68 := block run_69_65

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_78_0 : PLift (cut 69 78 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_78_0 : cut 69 78 0 12 = true := vizMemCalc_run_69_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_78_1 : PLift (cut 69 78 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_78_1 : cut 69 78 12 9 = true := vizMemCalc_run_69_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_78_2 : PLift (rest 69 78 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_78_2 : rest 69 78 21 = true := vizMemCalc_run_69_78_2.down
theorem row_69_78 : Rows 69 78 79 := single (bind run_69_78_0 (bind run_69_78_1 run_69_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_82_0 : PLift (cut 70 82 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_82_0 : cut 70 82 0 10 = true := vizMemCalc_run_70_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_82_1 : PLift (cut 70 82 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_82_1 : cut 70 82 10 5 = true := vizMemCalc_run_70_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_82_2 : PLift (cut 70 82 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_82_2 : cut 70 82 15 7 = true := vizMemCalc_run_70_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_82_3 : PLift (rest 70 82 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_82_3 : rest 70 82 22 = true := vizMemCalc_run_70_82_3.down
theorem row_70_82 : Rows 70 82 83 := single (bind run_70_82_0 (bind run_70_82_1 (bind run_70_82_2 run_70_82_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_85_0 : PLift (cut 71 85 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_85_0 : cut 71 85 0 10 = true := vizMemCalc_run_71_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_85_1 : PLift (cut 71 85 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_85_1 : cut 71 85 10 11 = true := vizMemCalc_run_71_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_85_2 : PLift (rest 71 85 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_85_2 : rest 71 85 21 = true := vizMemCalc_run_71_85_2.down
theorem row_71_85 : Rows 71 85 86 := single (bind run_71_85_0 (bind run_71_85_1 run_71_85_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_111 : PLift (many 71 111 21 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_111 : many 71 111 21 = true := vizMemCalc_run_71_111.down
theorem row_71_111 : Rows 71 111 132 := block run_71_111

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_49_0 : PLift (rest 72 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_49_0 : rest 72 49 0 = true := vizMemCalc_run_72_49_0.down
theorem row_72_49 : Rows 72 49 50 := single run_72_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_120_0 : PLift (cut 72 120 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_120_0 : cut 72 120 0 7 = true := vizMemCalc_run_72_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_120_1 : PLift (cut 72 120 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_120_1 : cut 72 120 7 4 = true := vizMemCalc_run_72_120_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_120_2 : PLift (rest 72 120 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_120_2 : rest 72 120 11 = true := vizMemCalc_run_72_120_2.down
theorem row_72_120 : Rows 72 120 121 := single (bind run_72_120_0 (bind run_72_120_1 run_72_120_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_77_0 : PLift (cut 73 77 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_77_0 : cut 73 77 0 17 = true := vizMemCalc_run_73_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_77_1 : PLift (rest 73 77 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_77_1 : rest 73 77 17 = true := vizMemCalc_run_73_77_1.down
theorem row_73_77 : Rows 73 77 78 := single (bind run_73_77_0 run_73_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_106_0 : PLift (rest 73 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_106_0 : rest 73 106 0 = true := vizMemCalc_run_73_106_0.down
theorem row_73_106 : Rows 73 106 107 := single run_73_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_114_0 : PLift (rest 73 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_114_0 : rest 73 114 0 = true := vizMemCalc_run_73_114_0.down
theorem row_73_114 : Rows 73 114 115 := single run_73_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_23_0 : PLift (cut 74 23 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_23_0 : cut 74 23 0 27 = true := vizMemCalc_run_74_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_23_1 : PLift (rest 74 23 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_23_1 : rest 74 23 27 = true := vizMemCalc_run_74_23_1.down
theorem row_74_23 : Rows 74 23 24 := single (bind run_74_23_0 run_74_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_32_0 : PLift (cut 74 32 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_32_0 : cut 74 32 0 18 = true := vizMemCalc_run_74_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_32_1 : PLift (cut 74 32 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_32_1 : cut 74 32 18 11 = true := vizMemCalc_run_74_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_32_2 : PLift (cut 74 32 29 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_32_2 : cut 74 32 29 8 = true := vizMemCalc_run_74_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_32_3 : PLift (rest 74 32 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_32_3 : rest 74 32 37 = true := vizMemCalc_run_74_32_3.down
theorem row_74_32 : Rows 74 32 33 := single (bind run_74_32_0 (bind run_74_32_1 (bind run_74_32_2 run_74_32_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_65_0 : PLift (cut 74 65 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_65_0 : cut 74 65 0 9 = true := vizMemCalc_run_74_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_65_1 : PLift (rest 74 65 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_65_1 : rest 74 65 9 = true := vizMemCalc_run_74_65_1.down
theorem row_74_65 : Rows 74 65 66 := single (bind run_74_65_0 run_74_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_118_0 : PLift (cut 74 118 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_118_0 : cut 74 118 0 8 = true := vizMemCalc_run_74_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_118_1 : PLift (rest 74 118 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_118_1 : rest 74 118 8 = true := vizMemCalc_run_74_118_1.down
theorem row_74_118 : Rows 74 118 119 := single (bind run_74_118_0 run_74_118_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_3_0 : PLift (rest 75 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_3_0 : rest 75 3 0 = true := vizMemCalc_run_75_3_0.down
theorem row_75_3 : Rows 75 3 4 := single run_75_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_10_0 : PLift (cut 76 10 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_10_0 : cut 76 10 0 37 = true := vizMemCalc_run_76_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_10_1 : PLift (rest 76 10 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_10_1 : rest 76 10 37 = true := vizMemCalc_run_76_10_1.down
theorem row_76_10 : Rows 76 10 11 := single (bind run_76_10_0 run_76_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_27_0 : PLift (cut 76 27 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_27_0 : cut 76 27 0 21 = true := vizMemCalc_run_76_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_27_1 : PLift (cut 76 27 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_27_1 : cut 76 27 21 6 = true := vizMemCalc_run_76_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_27_2 : PLift (cut 76 27 27 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_27_2 : cut 76 27 27 10 = true := vizMemCalc_run_76_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_27_3 : PLift (cut 76 27 37 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_27_3 : cut 76 27 37 6 = true := vizMemCalc_run_76_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_27_4 : PLift (rest 76 27 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_27_4 : rest 76 27 43 = true := vizMemCalc_run_76_27_4.down
theorem row_76_27 : Rows 76 27 28 := single (bind run_76_27_0 (bind run_76_27_1 (bind run_76_27_2 (bind run_76_27_3 run_76_27_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_0 : PLift (cut 76 48 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_0 : cut 76 48 0 3 = true := vizMemCalc_run_76_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_1 : PLift (cut 76 48 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_1 : cut 76 48 3 3 = true := vizMemCalc_run_76_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_2 : PLift (cut 76 48 6 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_2 : cut 76 48 6 9 = true := vizMemCalc_run_76_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_3 : PLift (cut 76 48 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_3 : cut 76 48 15 5 = true := vizMemCalc_run_76_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_4 : PLift (cut 76 48 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_4 : cut 76 48 20 1 = true := vizMemCalc_run_76_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_5 : PLift (cut 76 48 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_5 : cut 76 48 21 6 = true := vizMemCalc_run_76_48_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_6 : PLift (cut 76 48 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_6 : cut 76 48 27 8 = true := vizMemCalc_run_76_48_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_7 : PLift (cut 76 48 35 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_7 : cut 76 48 35 4 = true := vizMemCalc_run_76_48_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_8 : PLift (cut 76 48 39 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_8 : cut 76 48 39 3 = true := vizMemCalc_run_76_48_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_9 : PLift (cut 76 48 42 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_9 : cut 76 48 42 1 = true := vizMemCalc_run_76_48_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_10 : PLift (cut 76 48 43 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_48_10 : cut 76 48 43 5 = true := vizMemCalc_run_76_48_10.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_48_11 : PLift (rest 76 48 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_48_11 : rest 76 48 48 = true := vizMemCalc_run_76_48_11.down
theorem row_76_48 : Rows 76 48 49 := single (bind run_76_48_0 (bind run_76_48_1 (bind run_76_48_2 (bind run_76_48_3 (bind run_76_48_4 (bind run_76_48_5 (bind run_76_48_6 (bind run_76_48_7 (bind run_76_48_8 (bind run_76_48_9 (bind run_76_48_10 run_76_48_11)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_82_0 : PLift (cut 76 82 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_82_0 : cut 76 82 0 12 = true := vizMemCalc_run_76_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_82_1 : PLift (cut 76 82 12 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_82_1 : cut 76 82 12 1 = true := vizMemCalc_run_76_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_82_2 : PLift (cut 76 82 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_82_2 : cut 76 82 13 11 = true := vizMemCalc_run_76_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_82_3 : PLift (cut 76 82 24 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_82_3 : cut 76 82 24 3 = true := vizMemCalc_run_76_82_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_82_4 : PLift (rest 76 82 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_82_4 : rest 76 82 27 = true := vizMemCalc_run_76_82_4.down
theorem row_76_82 : Rows 76 82 83 := single (bind run_76_82_0 (bind run_76_82_1 (bind run_76_82_2 (bind run_76_82_3 run_76_82_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_107_0 : PLift (rest 76 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_107_0 : rest 76 107 0 = true := vizMemCalc_run_76_107_0.down
theorem row_76_107 : Rows 76 107 108 := single run_76_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_6 : PLift (many 77 6 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_6 : many 77 6 2 = true := vizMemCalc_run_77_6.down
theorem row_77_6 : Rows 77 6 8 := block run_77_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_19_0 : PLift (cut 77 19 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_19_0 : cut 77 19 0 6 = true := vizMemCalc_run_77_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_19_1 : PLift (rest 77 19 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_19_1 : rest 77 19 6 = true := vizMemCalc_run_77_19_1.down
theorem row_77_19 : Rows 77 19 20 := single (bind run_77_19_0 run_77_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_2_0 : PLift (cut 78 2 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_2_0 : cut 78 2 0 6 = true := vizMemCalc_run_78_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_2_1 : PLift (rest 78 2 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_2_1 : rest 78 2 6 = true := vizMemCalc_run_78_2_1.down
theorem row_78_2 : Rows 78 2 3 := single (bind run_78_2_0 run_78_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_44_0 : PLift (cut 80 44 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_44_0 : cut 80 44 0 17 = true := vizMemCalc_run_80_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_44_1 : PLift (cut 80 44 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_44_1 : cut 80 44 17 3 = true := vizMemCalc_run_80_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_44_2 : PLift (rest 80 44 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_44_2 : rest 80 44 20 = true := vizMemCalc_run_80_44_2.down
theorem row_80_44 : Rows 80 44 45 := single (bind run_80_44_0 (bind run_80_44_1 run_80_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_59_0 : PLift (cut 80 59 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_59_0 : cut 80 59 0 11 = true := vizMemCalc_run_80_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_59_1 : PLift (cut 80 59 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_59_1 : cut 80 59 11 5 = true := vizMemCalc_run_80_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_59_2 : PLift (cut 80 59 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_59_2 : cut 80 59 16 6 = true := vizMemCalc_run_80_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_59_3 : PLift (cut 80 59 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_59_3 : cut 80 59 22 8 = true := vizMemCalc_run_80_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_59_4 : PLift (rest 80 59 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_59_4 : rest 80 59 30 = true := vizMemCalc_run_80_59_4.down
theorem row_80_59 : Rows 80 59 60 := single (bind run_80_59_0 (bind run_80_59_1 (bind run_80_59_2 (bind run_80_59_3 run_80_59_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_81_0 : PLift (rest 84 81 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_81_0 : rest 84 81 0 = true := vizMemCalc_run_84_81_0.down
theorem row_84_81 : Rows 84 81 82 := single run_84_81_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_29_0 : PLift (rest 85 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_29_0 : rest 85 29 0 = true := vizMemCalc_run_85_29_0.down
theorem row_85_29 : Rows 85 29 30 := single run_85_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_19_0 : PLift (cut 86 19 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_19_0 : cut 86 19 0 3 = true := vizMemCalc_run_86_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_19_1 : PLift (rest 86 19 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_19_1 : rest 86 19 3 = true := vizMemCalc_run_86_19_1.down
theorem row_86_19 : Rows 86 19 20 := single (bind run_86_19_0 run_86_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_22_0 : PLift (cut 88 22 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_22_0 : cut 88 22 0 11 = true := vizMemCalc_run_88_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_22_1 : PLift (cut 88 22 11 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_22_1 : cut 88 22 11 10 = true := vizMemCalc_run_88_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_22_2 : PLift (cut 88 22 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_22_2 : cut 88 22 21 12 = true := vizMemCalc_run_88_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_22_3 : PLift (cut 88 22 33 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_22_3 : cut 88 22 33 5 = true := vizMemCalc_run_88_22_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_22_4 : PLift (cut 88 22 38 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_22_4 : cut 88 22 38 3 = true := vizMemCalc_run_88_22_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_22_5 : PLift (rest 88 22 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_22_5 : rest 88 22 41 = true := vizMemCalc_run_88_22_5.down
theorem row_88_22 : Rows 88 22 23 := single (bind run_88_22_0 (bind run_88_22_1 (bind run_88_22_2 (bind run_88_22_3 (bind run_88_22_4 run_88_22_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_114_0 : PLift (cut 88 114 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_114_0 : cut 88 114 0 10 = true := vizMemCalc_run_88_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_114_1 : PLift (rest 88 114 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_114_1 : rest 88 114 10 = true := vizMemCalc_run_88_114_1.down
theorem row_88_114 : Rows 88 114 115 := single (bind run_88_114_0 run_88_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_6_0 : PLift (cut 89 6 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_6_0 : cut 89 6 0 10 = true := vizMemCalc_run_89_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_6_1 : PLift (rest 89 6 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_6_1 : rest 89 6 10 = true := vizMemCalc_run_89_6_1.down
theorem row_89_6 : Rows 89 6 7 := single (bind run_89_6_0 run_89_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_32_0 : PLift (cut 89 32 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_32_0 : cut 89 32 0 28 = true := vizMemCalc_run_89_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_32_1 : PLift (rest 89 32 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_32_1 : rest 89 32 28 = true := vizMemCalc_run_89_32_1.down
theorem row_89_32 : Rows 89 32 33 := single (bind run_89_32_0 run_89_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_17_0 : PLift (rest 97 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_17_0 : rest 97 17 0 = true := vizMemCalc_run_97_17_0.down
theorem row_97_17 : Rows 97 17 18 := single run_97_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_83_0 : PLift (cut 97 83 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_83_0 : cut 97 83 0 13 = true := vizMemCalc_run_97_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_83_1 : PLift (rest 97 83 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_83_1 : rest 97 83 13 = true := vizMemCalc_run_97_83_1.down
theorem row_97_83 : Rows 97 83 84 := single (bind run_97_83_0 run_97_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_35_0 : PLift (rest 100 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_35_0 : rest 100 35 0 = true := vizMemCalc_run_100_35_0.down
theorem row_100_35 : Rows 100 35 36 := single run_100_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_8_0 : PLift (cut 101 8 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_8_0 : cut 101 8 0 9 = true := vizMemCalc_run_101_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_8_1 : PLift (rest 101 8 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_8_1 : rest 101 8 9 = true := vizMemCalc_run_101_8_1.down
theorem row_101_8 : Rows 101 8 9 := single (bind run_101_8_0 run_101_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_67_0 : PLift (rest 102 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_67_0 : rest 102 67 0 = true := vizMemCalc_run_102_67_0.down
theorem row_102_67 : Rows 102 67 68 := single run_102_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_14_0 : PLift (cut 104 14 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_14_0 : cut 104 14 0 9 = true := vizMemCalc_run_104_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_14_1 : PLift (rest 104 14 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_14_1 : rest 104 14 9 = true := vizMemCalc_run_104_14_1.down
theorem row_104_14 : Rows 104 14 15 := single (bind run_104_14_0 run_104_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_70 : PLift (many 109 70 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_70 : many 109 70 3 = true := vizMemCalc_run_109_70.down
theorem row_109_70 : Rows 109 70 73 := block run_109_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_19_0 : PLift (rest 113 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_19_0 : rest 113 19 0 = true := vizMemCalc_run_113_19_0.down
theorem row_113_19 : Rows 113 19 20 := single run_113_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_6_0 : PLift (rest 118 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_6_0 : rest 118 6 0 = true := vizMemCalc_run_118_6_0.down
theorem row_118_6 : Rows 118 6 7 := single run_118_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_44_0 : PLift (cut 118 44 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_44_0 : cut 118 44 0 20 = true := vizMemCalc_run_118_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_44_1 : PLift (cut 118 44 20 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_44_1 : cut 118 44 20 15 = true := vizMemCalc_run_118_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_44_2 : PLift (rest 118 44 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_44_2 : rest 118 44 35 = true := vizMemCalc_run_118_44_2.down
theorem row_118_44 : Rows 118 44 45 := single (bind run_118_44_0 (bind run_118_44_1 run_118_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_36_0 : PLift (cut 119 36 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_36_0 : cut 119 36 0 15 = true := vizMemCalc_run_119_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_36_1 : PLift (cut 119 36 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_36_1 : cut 119 36 15 10 = true := vizMemCalc_run_119_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_36_2 : PLift (cut 119 36 25 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_36_2 : cut 119 36 25 10 = true := vizMemCalc_run_119_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_36_3 : PLift (rest 119 36 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_36_3 : rest 119 36 35 = true := vizMemCalc_run_119_36_3.down
theorem row_119_36 : Rows 119 36 37 := single (bind run_119_36_0 (bind run_119_36_1 (bind run_119_36_2 run_119_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_113_0 : PLift (rest 119 113 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_113_0 : rest 119 113 0 = true := vizMemCalc_run_119_113_0.down
theorem row_119_113 : Rows 119 113 114 := single run_119_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_114_0 : PLift (cut 119 114 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_114_0 : cut 119 114 0 9 = true := vizMemCalc_run_119_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_114_1 : PLift (rest 119 114 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_114_1 : rest 119 114 9 = true := vizMemCalc_run_119_114_1.down
theorem row_119_114 : Rows 119 114 115 := single (bind run_119_114_0 run_119_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_0 : PLift (many 120 0 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_120_0 : many 120 0 6 = true := vizMemCalc_run_120_0.down
theorem row_120_0 : Rows 120 0 6 := block run_120_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_11 : PLift (many 121 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_11 : many 121 11 2 = true := vizMemCalc_run_121_11.down
theorem row_121_11 : Rows 121 11 13 := block run_121_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_9 : PLift (many 123 9 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_123_9 : many 123 9 3 = true := vizMemCalc_run_123_9.down
theorem row_123_9 : Rows 123 9 12 := block run_123_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_65_0 : PLift (cut 124 65 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_65_0 : cut 124 65 0 8 = true := vizMemCalc_run_124_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_65_1 : PLift (rest 124 65 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_65_1 : rest 124 65 8 = true := vizMemCalc_run_124_65_1.down
theorem row_124_65 : Rows 124 65 66 := single (bind run_124_65_0 run_124_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_73_0 : PLift (cut 125 73 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_73_0 : cut 125 73 0 8 = true := vizMemCalc_run_125_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_73_1 : PLift (cut 125 73 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_73_1 : cut 125 73 8 3 = true := vizMemCalc_run_125_73_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_73_2 : PLift (rest 125 73 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_73_2 : rest 125 73 11 = true := vizMemCalc_run_125_73_2.down
theorem row_125_73 : Rows 125 73 74 := single (bind run_125_73_0 (bind run_125_73_1 run_125_73_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_98_0 : PLift (cut 125 98 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_98_0 : cut 125 98 0 4 = true := vizMemCalc_run_125_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_98_1 : PLift (rest 125 98 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_98_1 : rest 125 98 4 = true := vizMemCalc_run_125_98_1.down
theorem row_125_98 : Rows 125 98 99 := single (bind run_125_98_0 run_125_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_107_0 : PLift (cut 125 107 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_107_0 : cut 125 107 0 4 = true := vizMemCalc_run_125_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_107_1 : PLift (cut 125 107 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_107_1 : cut 125 107 4 1 = true := vizMemCalc_run_125_107_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_107_2 : PLift (cut 125 107 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_107_2 : cut 125 107 5 5 = true := vizMemCalc_run_125_107_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_107_3 : PLift (rest 125 107 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_107_3 : rest 125 107 10 = true := vizMemCalc_run_125_107_3.down
theorem row_125_107 : Rows 125 107 108 := single (bind run_125_107_0 (bind run_125_107_1 (bind run_125_107_2 run_125_107_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_9_0 : PLift (rest 126 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_9_0 : rest 126 9 0 = true := vizMemCalc_run_126_9_0.down
theorem row_126_9 : Rows 126 9 10 := single run_126_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_16 : PLift (many 126 16 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_16 : many 126 16 4 = true := vizMemCalc_run_126_16.down
theorem row_126_16 : Rows 126 16 20 := block run_126_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_53_0 : PLift (rest 126 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_53_0 : rest 126 53 0 = true := vizMemCalc_run_126_53_0.down
theorem row_126_53 : Rows 126 53 54 := single run_126_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_62_0 : PLift (cut 129 62 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_62_0 : cut 129 62 0 16 = true := vizMemCalc_run_129_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_62_1 : PLift (cut 129 62 16 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_62_1 : cut 129 62 16 34 = true := vizMemCalc_run_129_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_62_2 : PLift (rest 129 62 50 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_62_2 : rest 129 62 50 = true := vizMemCalc_run_129_62_2.down
theorem row_129_62 : Rows 129 62 63 := single (bind run_129_62_0 (bind run_129_62_1 run_129_62_2))


end KTen.SupportBatch
