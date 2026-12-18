import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_12 : PLift (many 19 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_19_12 : many 19 12 2 = true := vizMemCalc_run_19_12.down
theorem row_19_12 : Rows 19 12 14 := block run_19_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_11 : PLift (many 31 11 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_31_11 : many 31 11 9 = true := vizMemCalc_run_31_11.down
theorem row_31_11 : Rows 31 11 20 := block run_31_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_45 : PLift (many 36 45 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_45 : many 36 45 2 = true := vizMemCalc_run_36_45.down
theorem row_36_45 : Rows 36 45 47 := block run_36_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_40_0 : PLift (rest 45 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_40_0 : rest 45 40 0 = true := vizMemCalc_run_45_40_0.down
theorem row_45_40 : Rows 45 40 41 := single run_45_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_56_0 : PLift (cut 45 56 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_56_0 : cut 45 56 0 14 = true := vizMemCalc_run_45_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_56_1 : PLift (cut 45 56 14 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_56_1 : cut 45 56 14 16 = true := vizMemCalc_run_45_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_56_2 : PLift (rest 45 56 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_56_2 : rest 45 56 30 = true := vizMemCalc_run_45_56_2.down
theorem row_45_56 : Rows 45 56 57 := single (bind run_45_56_0 (bind run_45_56_1 run_45_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_16 : PLift (many 47 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_16 : many 47 16 2 = true := vizMemCalc_run_47_16.down
theorem row_47_16 : Rows 47 16 18 := block run_47_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_84 : PLift (many 47 84 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_84 : many 47 84 4 = true := vizMemCalc_run_47_84.down
theorem row_47_84 : Rows 47 84 88 := block run_47_84

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_11 : PLift (many 48 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_11 : many 48 11 2 = true := vizMemCalc_run_48_11.down
theorem row_48_11 : Rows 48 11 13 := block run_48_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_74_0 : PLift (cut 48 74 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_74_0 : cut 48 74 0 19 = true := vizMemCalc_run_48_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_74_1 : PLift (rest 48 74 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_74_1 : rest 48 74 19 = true := vizMemCalc_run_48_74_1.down
theorem row_48_74 : Rows 48 74 75 := single (bind run_48_74_0 run_48_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_42_0 : PLift (cut 49 42 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_42_0 : cut 49 42 0 35 = true := vizMemCalc_run_49_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_42_1 : PLift (rest 49 42 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_42_1 : rest 49 42 35 = true := vizMemCalc_run_49_42_1.down
theorem row_49_42 : Rows 49 42 43 := single (bind run_49_42_0 run_49_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_2_0 : PLift (rest 50 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_2_0 : rest 50 2 0 = true := vizMemCalc_run_50_2_0.down
theorem row_50_2 : Rows 50 2 3 := single run_50_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_33_0 : PLift (cut 50 33 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_33_0 : cut 50 33 0 29 = true := vizMemCalc_run_50_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_33_1 : PLift (rest 50 33 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_33_1 : rest 50 33 29 = true := vizMemCalc_run_50_33_1.down
theorem row_50_33 : Rows 50 33 34 := single (bind run_50_33_0 run_50_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_81_0 : PLift (cut 50 81 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_81_0 : cut 50 81 0 15 = true := vizMemCalc_run_50_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_81_1 : PLift (rest 50 81 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_81_1 : rest 50 81 15 = true := vizMemCalc_run_50_81_1.down
theorem row_50_81 : Rows 50 81 82 := single (bind run_50_81_0 run_50_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_25_0 : PLift (cut 51 25 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_25_0 : cut 51 25 0 34 = true := vizMemCalc_run_51_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_25_1 : PLift (rest 51 25 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_25_1 : rest 51 25 34 = true := vizMemCalc_run_51_25_1.down
theorem row_51_25 : Rows 51 25 26 := single (bind run_51_25_0 run_51_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_101_0 : PLift (cut 51 101 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_101_0 : cut 51 101 0 6 = true := vizMemCalc_run_51_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_101_1 : PLift (cut 51 101 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_101_1 : cut 51 101 6 1 = true := vizMemCalc_run_51_101_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_101_2 : PLift (rest 51 101 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_101_2 : rest 51 101 7 = true := vizMemCalc_run_51_101_2.down
theorem row_51_101 : Rows 51 101 102 := single (bind run_51_101_0 (bind run_51_101_1 run_51_101_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_59_0 : PLift (cut 52 59 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_59_0 : cut 52 59 0 13 = true := vizMemCalc_run_52_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_59_1 : PLift (cut 52 59 13 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_59_1 : cut 52 59 13 16 = true := vizMemCalc_run_52_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_59_2 : PLift (cut 52 59 29 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_59_2 : cut 52 59 29 16 = true := vizMemCalc_run_52_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_59_3 : PLift (rest 52 59 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_59_3 : rest 52 59 45 = true := vizMemCalc_run_52_59_3.down
theorem row_52_59 : Rows 52 59 60 := single (bind run_52_59_0 (bind run_52_59_1 (bind run_52_59_2 run_52_59_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_88_0 : PLift (cut 52 88 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_88_0 : cut 52 88 0 12 = true := vizMemCalc_run_52_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_88_1 : PLift (cut 52 88 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_88_1 : cut 52 88 12 12 = true := vizMemCalc_run_52_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_88_2 : PLift (cut 52 88 24 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_88_2 : cut 52 88 24 2 = true := vizMemCalc_run_52_88_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_88_3 : PLift (rest 52 88 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_88_3 : rest 52 88 26 = true := vizMemCalc_run_52_88_3.down
theorem row_52_88 : Rows 52 88 89 := single (bind run_52_88_0 (bind run_52_88_1 (bind run_52_88_2 run_52_88_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_111_0 : PLift (rest 52 111 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_111_0 : rest 52 111 0 = true := vizMemCalc_run_52_111_0.down
theorem row_52_111 : Rows 52 111 112 := single run_52_111_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_42_0 : PLift (rest 54 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_42_0 : rest 54 42 0 = true := vizMemCalc_run_54_42_0.down
theorem row_54_42 : Rows 54 42 43 := single run_54_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_60_0 : PLift (rest 54 60 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_60_0 : rest 54 60 0 = true := vizMemCalc_run_54_60_0.down
theorem row_54_60 : Rows 54 60 61 := single run_54_60_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_85_0 : PLift (rest 54 85 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_85_0 : rest 54 85 0 = true := vizMemCalc_run_54_85_0.down
theorem row_54_85 : Rows 54 85 86 := single run_54_85_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_13_0 : PLift (cut 55 13 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_13_0 : cut 55 13 0 11 = true := vizMemCalc_run_55_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_13_1 : PLift (rest 55 13 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_13_1 : rest 55 13 11 = true := vizMemCalc_run_55_13_1.down
theorem row_55_13 : Rows 55 13 14 := single (bind run_55_13_0 run_55_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_51_0 : PLift (cut 55 51 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_51_0 : cut 55 51 0 27 = true := vizMemCalc_run_55_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_51_1 : PLift (cut 55 51 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_51_1 : cut 55 51 27 4 = true := vizMemCalc_run_55_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_51_2 : PLift (rest 55 51 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_51_2 : rest 55 51 31 = true := vizMemCalc_run_55_51_2.down
theorem row_55_51 : Rows 55 51 52 := single (bind run_55_51_0 (bind run_55_51_1 run_55_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_62_0 : PLift (cut 55 62 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_62_0 : cut 55 62 0 20 = true := vizMemCalc_run_55_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_62_1 : PLift (rest 55 62 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_62_1 : rest 55 62 20 = true := vizMemCalc_run_55_62_1.down
theorem row_55_62 : Rows 55 62 63 := single (bind run_55_62_0 run_55_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_88_0 : PLift (cut 58 88 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_88_0 : cut 58 88 0 5 = true := vizMemCalc_run_58_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_88_1 : PLift (cut 58 88 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_88_1 : cut 58 88 5 4 = true := vizMemCalc_run_58_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_88_2 : PLift (rest 58 88 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_88_2 : rest 58 88 9 = true := vizMemCalc_run_58_88_2.down
theorem row_58_88 : Rows 58 88 89 := single (bind run_58_88_0 (bind run_58_88_1 run_58_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_44 : PLift (many 60 44 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_44 : many 60 44 2 = true := vizMemCalc_run_60_44.down
theorem row_60_44 : Rows 60 44 46 := block run_60_44

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_33_0 : PLift (rest 62 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_33_0 : rest 62 33 0 = true := vizMemCalc_run_62_33_0.down
theorem row_62_33 : Rows 62 33 34 := single run_62_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_32_0 : PLift (cut 63 32 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_32_0 : cut 63 32 0 9 = true := vizMemCalc_run_63_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_32_1 : PLift (rest 63 32 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_32_1 : rest 63 32 9 = true := vizMemCalc_run_63_32_1.down
theorem row_63_32 : Rows 63 32 33 := single (bind run_63_32_0 run_63_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_48 : PLift (many 65 48 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_48 : many 65 48 2 = true := vizMemCalc_run_65_48.down
theorem row_65_48 : Rows 65 48 50 := block run_65_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_13 : PLift (many 67 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_13 : many 67 13 2 = true := vizMemCalc_run_67_13.down
theorem row_67_13 : Rows 67 13 15 := block run_67_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_63_0 : PLift (rest 69 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_63_0 : rest 69 63 0 = true := vizMemCalc_run_69_63_0.down
theorem row_69_63 : Rows 69 63 64 := single run_69_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_35_0 : PLift (cut 70 35 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_35_0 : cut 70 35 0 9 = true := vizMemCalc_run_70_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_35_1 : PLift (cut 70 35 9 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_35_1 : cut 70 35 9 13 = true := vizMemCalc_run_70_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_35_2 : PLift (cut 70 35 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_35_2 : cut 70 35 22 5 = true := vizMemCalc_run_70_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_35_3 : PLift (cut 70 35 27 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_35_3 : cut 70 35 27 2 = true := vizMemCalc_run_70_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_35_4 : PLift (rest 70 35 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_35_4 : rest 70 35 29 = true := vizMemCalc_run_70_35_4.down
theorem row_70_35 : Rows 70 35 36 := single (bind run_70_35_0 (bind run_70_35_1 (bind run_70_35_2 (bind run_70_35_3 run_70_35_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_1_0 : PLift (rest 71 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_1_0 : rest 71 1 0 = true := vizMemCalc_run_71_1_0.down
theorem row_71_1 : Rows 71 1 2 := single run_71_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_41_0 : PLift (cut 72 41 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_41_0 : cut 72 41 0 22 = true := vizMemCalc_run_72_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_41_1 : PLift (cut 72 41 22 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_41_1 : cut 72 41 22 19 = true := vizMemCalc_run_72_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_41_2 : PLift (rest 72 41 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_41_2 : rest 72 41 41 = true := vizMemCalc_run_72_41_2.down
theorem row_72_41 : Rows 72 41 42 := single (bind run_72_41_0 (bind run_72_41_1 run_72_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_60_0 : PLift (cut 73 60 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_60_0 : cut 73 60 0 16 = true := vizMemCalc_run_73_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_60_1 : PLift (cut 73 60 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_60_1 : cut 73 60 16 11 = true := vizMemCalc_run_73_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_60_2 : PLift (cut 73 60 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_60_2 : cut 73 60 27 7 = true := vizMemCalc_run_73_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_60_3 : PLift (rest 73 60 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_60_3 : rest 73 60 34 = true := vizMemCalc_run_73_60_3.down
theorem row_73_60 : Rows 73 60 61 := single (bind run_73_60_0 (bind run_73_60_1 (bind run_73_60_2 run_73_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_98 : PLift (many 73 98 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_98 : many 73 98 2 = true := vizMemCalc_run_73_98.down
theorem row_73_98 : Rows 73 98 100 := block run_73_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_104_0 : PLift (rest 73 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_104_0 : rest 73 104 0 = true := vizMemCalc_run_73_104_0.down
theorem row_73_104 : Rows 73 104 105 := single run_73_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_122_0 : PLift (rest 73 122 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_122_0 : rest 73 122 0 = true := vizMemCalc_run_73_122_0.down
theorem row_73_122 : Rows 73 122 123 := single run_73_122_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_87_0 : PLift (cut 74 87 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_87_0 : cut 74 87 0 1 = true := vizMemCalc_run_74_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_87_1 : PLift (cut 74 87 1 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_87_1 : cut 74 87 1 4 = true := vizMemCalc_run_74_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_87_2 : PLift (cut 74 87 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_87_2 : cut 74 87 5 5 = true := vizMemCalc_run_74_87_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_87_3 : PLift (cut 74 87 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_87_3 : cut 74 87 10 4 = true := vizMemCalc_run_74_87_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_87_4 : PLift (cut 74 87 14 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_87_4 : cut 74 87 14 9 = true := vizMemCalc_run_74_87_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_87_5 : PLift (rest 74 87 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_87_5 : rest 74 87 23 = true := vizMemCalc_run_74_87_5.down
theorem row_74_87 : Rows 74 87 88 := single (bind run_74_87_0 (bind run_74_87_1 (bind run_74_87_2 (bind run_74_87_3 (bind run_74_87_4 run_74_87_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_41_0 : PLift (cut 75 41 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_41_0 : cut 75 41 0 27 = true := vizMemCalc_run_75_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_41_1 : PLift (rest 75 41 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_41_1 : rest 75 41 27 = true := vizMemCalc_run_75_41_1.down
theorem row_75_41 : Rows 75 41 42 := single (bind run_75_41_0 run_75_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_51_0 : PLift (cut 76 51 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_51_0 : cut 76 51 0 28 = true := vizMemCalc_run_76_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_51_1 : PLift (cut 76 51 28 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_51_1 : cut 76 51 28 3 = true := vizMemCalc_run_76_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_51_2 : PLift (cut 76 51 31 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_51_2 : cut 76 51 31 10 = true := vizMemCalc_run_76_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_51_3 : PLift (cut 76 51 41 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_51_3 : cut 76 51 41 7 = true := vizMemCalc_run_76_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_51_4 : PLift (rest 76 51 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_51_4 : rest 76 51 48 = true := vizMemCalc_run_76_51_4.down
theorem row_76_51 : Rows 76 51 52 := single (bind run_76_51_0 (bind run_76_51_1 (bind run_76_51_2 (bind run_76_51_3 run_76_51_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_86_0 : PLift (cut 76 86 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_86_0 : cut 76 86 0 12 = true := vizMemCalc_run_76_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_86_1 : PLift (cut 76 86 12 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_86_1 : cut 76 86 12 14 = true := vizMemCalc_run_76_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_86_2 : PLift (rest 76 86 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_86_2 : rest 76 86 26 = true := vizMemCalc_run_76_86_2.down
theorem row_76_86 : Rows 76 86 87 := single (bind run_76_86_0 (bind run_76_86_1 run_76_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_10_0 : PLift (cut 77 10 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_10_0 : cut 77 10 0 6 = true := vizMemCalc_run_77_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_10_1 : PLift (rest 77 10 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_10_1 : rest 77 10 6 = true := vizMemCalc_run_77_10_1.down
theorem row_77_10 : Rows 77 10 11 := single (bind run_77_10_0 run_77_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_20_0 : PLift (rest 77 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_20_0 : rest 77 20 0 = true := vizMemCalc_run_77_20_0.down
theorem row_77_20 : Rows 77 20 21 := single run_77_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_45_0 : PLift (cut 79 45 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_45_0 : cut 79 45 0 17 = true := vizMemCalc_run_79_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_45_1 : PLift (rest 79 45 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_45_1 : rest 79 45 17 = true := vizMemCalc_run_79_45_1.down
theorem row_79_45 : Rows 79 45 46 := single (bind run_79_45_0 run_79_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_30_0 : PLift (cut 80 30 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_30_0 : cut 80 30 0 32 = true := vizMemCalc_run_80_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_30_1 : PLift (rest 80 30 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_30_1 : rest 80 30 32 = true := vizMemCalc_run_80_30_1.down
theorem row_80_30 : Rows 80 30 31 := single (bind run_80_30_0 run_80_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_38_0 : PLift (rest 80 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_38_0 : rest 80 38 0 = true := vizMemCalc_run_80_38_0.down
theorem row_80_38 : Rows 80 38 39 := single run_80_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_33_0 : PLift (cut 81 33 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_33_0 : cut 81 33 0 18 = true := vizMemCalc_run_81_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_33_1 : PLift (rest 81 33 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_33_1 : rest 81 33 18 = true := vizMemCalc_run_81_33_1.down
theorem row_81_33 : Rows 81 33 34 := single (bind run_81_33_0 run_81_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_5_0 : PLift (rest 82 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_5_0 : rest 82 5 0 = true := vizMemCalc_run_82_5_0.down
theorem row_82_5 : Rows 82 5 6 := single run_82_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_36_0 : PLift (cut 82 36 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_36_0 : cut 82 36 0 10 = true := vizMemCalc_run_82_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_36_1 : PLift (cut 82 36 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_36_1 : cut 82 36 10 12 = true := vizMemCalc_run_82_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_36_2 : PLift (cut 82 36 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_36_2 : cut 82 36 22 6 = true := vizMemCalc_run_82_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_36_3 : PLift (cut 82 36 28 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_36_3 : cut 82 36 28 9 = true := vizMemCalc_run_82_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_36_4 : PLift (rest 82 36 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_36_4 : rest 82 36 37 = true := vizMemCalc_run_82_36_4.down
theorem row_82_36 : Rows 82 36 37 := single (bind run_82_36_0 (bind run_82_36_1 (bind run_82_36_2 (bind run_82_36_3 run_82_36_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_42_0 : PLift (cut 82 42 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_42_0 : cut 82 42 0 22 = true := vizMemCalc_run_82_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_42_1 : PLift (cut 82 42 22 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_42_1 : cut 82 42 22 9 = true := vizMemCalc_run_82_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_42_2 : PLift (rest 82 42 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_42_2 : rest 82 42 31 = true := vizMemCalc_run_82_42_2.down
theorem row_82_42 : Rows 82 42 43 := single (bind run_82_42_0 (bind run_82_42_1 run_82_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_101_0 : PLift (rest 82 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_101_0 : rest 82 101 0 = true := vizMemCalc_run_82_101_0.down
theorem row_82_101 : Rows 82 101 102 := single run_82_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_0_0 : PLift (cut 84 0 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_0_0 : cut 84 0 0 22 = true := vizMemCalc_run_84_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_0_1 : PLift (rest 84 0 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_0_1 : rest 84 0 22 = true := vizMemCalc_run_84_0_1.down
theorem row_84_0 : Rows 84 0 1 := single (bind run_84_0_0 run_84_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_3_0 : PLift (cut 84 3 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_3_0 : cut 84 3 0 15 = true := vizMemCalc_run_84_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_3_1 : PLift (rest 84 3 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_3_1 : rest 84 3 15 = true := vizMemCalc_run_84_3_1.down
theorem row_84_3 : Rows 84 3 4 := single (bind run_84_3_0 run_84_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_7_0 : PLift (rest 86 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_7_0 : rest 86 7 0 = true := vizMemCalc_run_86_7_0.down
theorem row_86_7 : Rows 86 7 8 := single run_86_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_46_0 : PLift (cut 87 46 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_46_0 : cut 87 46 0 26 = true := vizMemCalc_run_87_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_46_1 : PLift (cut 87 46 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_46_1 : cut 87 46 26 5 = true := vizMemCalc_run_87_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_46_2 : PLift (rest 87 46 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_46_2 : rest 87 46 31 = true := vizMemCalc_run_87_46_2.down
theorem row_87_46 : Rows 87 46 47 := single (bind run_87_46_0 (bind run_87_46_1 run_87_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_88 : PLift (many 87 88 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_87_88 : many 87 88 2 = true := vizMemCalc_run_87_88.down
theorem row_87_88 : Rows 87 88 90 := block run_87_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_120_0 : PLift (cut 88 120 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_120_0 : cut 88 120 0 9 = true := vizMemCalc_run_88_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_120_1 : PLift (cut 88 120 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_120_1 : cut 88 120 9 2 = true := vizMemCalc_run_88_120_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_120_2 : PLift (rest 88 120 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_120_2 : rest 88 120 11 = true := vizMemCalc_run_88_120_2.down
theorem row_88_120 : Rows 88 120 121 := single (bind run_88_120_0 (bind run_88_120_1 run_88_120_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_4_0 : PLift (cut 89 4 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_4_0 : cut 89 4 0 13 = true := vizMemCalc_run_89_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_4_1 : PLift (rest 89 4 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_4_1 : rest 89 4 13 = true := vizMemCalc_run_89_4_1.down
theorem row_89_4 : Rows 89 4 5 := single (bind run_89_4_0 run_89_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_64_0 : PLift (cut 90 64 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_64_0 : cut 90 64 0 18 = true := vizMemCalc_run_90_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_64_1 : PLift (rest 90 64 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_64_1 : rest 90 64 18 = true := vizMemCalc_run_90_64_1.down
theorem row_90_64 : Rows 90 64 65 := single (bind run_90_64_0 run_90_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_92_11 : PLift (many 92 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_92_11 : many 92 11 2 = true := vizMemCalc_run_92_11.down
theorem row_92_11 : Rows 92 11 13 := block run_92_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_35_0 : PLift (cut 97 35 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_35_0 : cut 97 35 0 18 = true := vizMemCalc_run_97_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_35_1 : PLift (cut 97 35 18 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_35_1 : cut 97 35 18 18 = true := vizMemCalc_run_97_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_35_2 : PLift (rest 97 35 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_35_2 : rest 97 35 36 = true := vizMemCalc_run_97_35_2.down
theorem row_97_35 : Rows 97 35 36 := single (bind run_97_35_0 (bind run_97_35_1 run_97_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_0 : PLift (cut 97 45 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_0 : cut 97 45 0 5 = true := vizMemCalc_run_97_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_1 : PLift (cut 97 45 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_1 : cut 97 45 5 4 = true := vizMemCalc_run_97_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_2 : PLift (cut 97 45 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_2 : cut 97 45 9 5 = true := vizMemCalc_run_97_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_3 : PLift (cut 97 45 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_3 : cut 97 45 14 4 = true := vizMemCalc_run_97_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_4 : PLift (cut 97 45 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_4 : cut 97 45 18 3 = true := vizMemCalc_run_97_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_5 : PLift (cut 97 45 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_5 : cut 97 45 21 6 = true := vizMemCalc_run_97_45_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_6 : PLift (cut 97 45 27 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_6 : cut 97 45 27 5 = true := vizMemCalc_run_97_45_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_7 : PLift (cut 97 45 32 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_45_7 : cut 97 45 32 2 = true := vizMemCalc_run_97_45_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_45_8 : PLift (rest 97 45 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_45_8 : rest 97 45 34 = true := vizMemCalc_run_97_45_8.down
theorem row_97_45 : Rows 97 45 46 := single (bind run_97_45_0 (bind run_97_45_1 (bind run_97_45_2 (bind run_97_45_3 (bind run_97_45_4 (bind run_97_45_5 (bind run_97_45_6 (bind run_97_45_7 run_97_45_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_77_0 : PLift (cut 98 77 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_77_0 : cut 98 77 0 15 = true := vizMemCalc_run_98_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_77_1 : PLift (rest 98 77 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_77_1 : rest 98 77 15 = true := vizMemCalc_run_98_77_1.down
theorem row_98_77 : Rows 98 77 78 := single (bind run_98_77_0 run_98_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_61_0 : PLift (rest 101 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_61_0 : rest 101 61 0 = true := vizMemCalc_run_101_61_0.down
theorem row_101_61 : Rows 101 61 62 := single run_101_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_44_0 : PLift (cut 102 44 0 42 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_44_0 : cut 102 44 0 42 = true := vizMemCalc_run_102_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_44_1 : PLift (rest 102 44 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_44_1 : rest 102 44 42 = true := vizMemCalc_run_102_44_1.down
theorem row_102_44 : Rows 102 44 45 := single (bind run_102_44_0 run_102_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_49_0 : PLift (cut 102 49 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_49_0 : cut 102 49 0 9 = true := vizMemCalc_run_102_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_49_1 : PLift (cut 102 49 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_49_1 : cut 102 49 9 9 = true := vizMemCalc_run_102_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_49_2 : PLift (cut 102 49 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_49_2 : cut 102 49 18 8 = true := vizMemCalc_run_102_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_49_3 : PLift (cut 102 49 26 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_49_3 : cut 102 49 26 3 = true := vizMemCalc_run_102_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_49_4 : PLift (cut 102 49 29 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_49_4 : cut 102 49 29 5 = true := vizMemCalc_run_102_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_49_5 : PLift (rest 102 49 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_49_5 : rest 102 49 34 = true := vizMemCalc_run_102_49_5.down
theorem row_102_49 : Rows 102 49 50 := single (bind run_102_49_0 (bind run_102_49_1 (bind run_102_49_2 (bind run_102_49_3 (bind run_102_49_4 run_102_49_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_26_0 : PLift (cut 103 26 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_26_0 : cut 103 26 0 16 = true := vizMemCalc_run_103_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_26_1 : PLift (rest 103 26 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_26_1 : rest 103 26 16 = true := vizMemCalc_run_103_26_1.down
theorem row_103_26 : Rows 103 26 27 := single (bind run_103_26_0 run_103_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_37_0 : PLift (cut 103 37 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_37_0 : cut 103 37 0 19 = true := vizMemCalc_run_103_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_37_1 : PLift (rest 103 37 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_37_1 : rest 103 37 19 = true := vizMemCalc_run_103_37_1.down
theorem row_103_37 : Rows 103 37 38 := single (bind run_103_37_0 run_103_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_28_0 : PLift (cut 105 28 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_28_0 : cut 105 28 0 23 = true := vizMemCalc_run_105_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_28_1 : PLift (cut 105 28 23 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_28_1 : cut 105 28 23 10 = true := vizMemCalc_run_105_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_28_2 : PLift (rest 105 28 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_28_2 : rest 105 28 33 = true := vizMemCalc_run_105_28_2.down
theorem row_105_28 : Rows 105 28 29 := single (bind run_105_28_0 (bind run_105_28_1 run_105_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_58_0 : PLift (cut 105 58 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_58_0 : cut 105 58 0 25 = true := vizMemCalc_run_105_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_58_1 : PLift (cut 105 58 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_58_1 : cut 105 58 25 8 = true := vizMemCalc_run_105_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_58_2 : PLift (cut 105 58 33 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_58_2 : cut 105 58 33 6 = true := vizMemCalc_run_105_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_58_3 : PLift (cut 105 58 39 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_58_3 : cut 105 58 39 3 = true := vizMemCalc_run_105_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_58_4 : PLift (rest 105 58 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_58_4 : rest 105 58 42 = true := vizMemCalc_run_105_58_4.down
theorem row_105_58 : Rows 105 58 59 := single (bind run_105_58_0 (bind run_105_58_1 (bind run_105_58_2 (bind run_105_58_3 run_105_58_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_34_0 : PLift (cut 109 34 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_34_0 : cut 109 34 0 4 = true := vizMemCalc_run_109_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_34_1 : PLift (rest 109 34 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_34_1 : rest 109 34 4 = true := vizMemCalc_run_109_34_1.down
theorem row_109_34 : Rows 109 34 35 := single (bind run_109_34_0 run_109_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_55 : PLift (many 109 55 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_55 : many 109 55 4 = true := vizMemCalc_run_109_55.down
theorem row_109_55 : Rows 109 55 59 := block run_109_55

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_31_0 : PLift (cut 124 31 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_31_0 : cut 124 31 0 7 = true := vizMemCalc_run_124_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_31_1 : PLift (cut 124 31 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_31_1 : cut 124 31 7 6 = true := vizMemCalc_run_124_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_31_2 : PLift (cut 124 31 13 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_31_2 : cut 124 31 13 8 = true := vizMemCalc_run_124_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_31_3 : PLift (rest 124 31 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_31_3 : rest 124 31 21 = true := vizMemCalc_run_124_31_3.down
theorem row_124_31 : Rows 124 31 32 := single (bind run_124_31_0 (bind run_124_31_1 (bind run_124_31_2 run_124_31_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_80_0 : PLift (cut 125 80 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_80_0 : cut 125 80 0 9 = true := vizMemCalc_run_125_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_80_1 : PLift (cut 125 80 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_80_1 : cut 125 80 9 6 = true := vizMemCalc_run_125_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_80_2 : PLift (cut 125 80 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_80_2 : cut 125 80 15 5 = true := vizMemCalc_run_125_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_80_3 : PLift (rest 125 80 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_80_3 : rest 125 80 20 = true := vizMemCalc_run_125_80_3.down
theorem row_125_80 : Rows 125 80 81 := single (bind run_125_80_0 (bind run_125_80_1 (bind run_125_80_2 run_125_80_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_59_0 : PLift (cut 129 59 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_59_0 : cut 129 59 0 25 = true := vizMemCalc_run_129_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_59_1 : PLift (cut 129 59 25 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_59_1 : cut 129 59 25 5 = true := vizMemCalc_run_129_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_59_2 : PLift (rest 129 59 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_59_2 : rest 129 59 30 = true := vizMemCalc_run_129_59_2.down
theorem row_129_59 : Rows 129 59 60 := single (bind run_129_59_0 (bind run_129_59_1 run_129_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_88_0 : PLift (cut 129 88 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_88_0 : cut 129 88 0 17 = true := vizMemCalc_run_129_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_88_1 : PLift (cut 129 88 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_88_1 : cut 129 88 17 10 = true := vizMemCalc_run_129_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_88_2 : PLift (rest 129 88 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_88_2 : rest 129 88 27 = true := vizMemCalc_run_129_88_2.down
theorem row_129_88 : Rows 129 88 89 := single (bind run_129_88_0 (bind run_129_88_1 run_129_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_131 : PLift (many 129 131 35 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_129_131 : many 129 131 35 = true := vizMemCalc_run_129_131.down
theorem row_129_131 : Rows 129 131 166 := block run_129_131


end KTen.SupportBatch
