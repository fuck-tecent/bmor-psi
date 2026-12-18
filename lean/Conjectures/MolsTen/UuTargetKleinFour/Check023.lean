import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_15_8 : PLift (many 15 8 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_15_8 : many 15 8 3 = true := vizMemCalc_run_15_8.down
theorem row_15_8 : Rows 15 8 11 := block run_15_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_12 : PLift (many 16 12 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_16_12 : many 16 12 6 = true := vizMemCalc_run_16_12.down
theorem row_16_12 : Rows 16 12 18 := block run_16_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_21_0 : PLift (cut 27 21 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_21_0 : cut 27 21 0 32 = true := vizMemCalc_run_27_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_21_1 : PLift (rest 27 21 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_21_1 : rest 27 21 32 = true := vizMemCalc_run_27_21_1.down
theorem row_27_21 : Rows 27 21 22 := single (bind run_27_21_0 run_27_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_1 : PLift (many 31 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_31_1 : many 31 1 2 = true := vizMemCalc_run_31_1.down
theorem row_31_1 : Rows 31 1 3 := block run_31_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_19 : PLift (many 44 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_19 : many 44 19 2 = true := vizMemCalc_run_44_19.down
theorem row_44_19 : Rows 44 19 21 := block run_44_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_39_0 : PLift (cut 45 39 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_39_0 : cut 45 39 0 11 = true := vizMemCalc_run_45_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_39_1 : PLift (cut 45 39 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_39_1 : cut 45 39 11 4 = true := vizMemCalc_run_45_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_39_2 : PLift (cut 45 39 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_39_2 : cut 45 39 15 5 = true := vizMemCalc_run_45_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_39_3 : PLift (cut 45 39 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_39_3 : cut 45 39 20 4 = true := vizMemCalc_run_45_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_39_4 : PLift (cut 45 39 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_39_4 : cut 45 39 24 6 = true := vizMemCalc_run_45_39_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_39_5 : PLift (rest 45 39 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_39_5 : rest 45 39 30 = true := vizMemCalc_run_45_39_5.down
theorem row_45_39 : Rows 45 39 40 := single (bind run_45_39_0 (bind run_45_39_1 (bind run_45_39_2 (bind run_45_39_3 (bind run_45_39_4 run_45_39_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_75_0 : PLift (cut 46 75 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_75_0 : cut 46 75 0 2 = true := vizMemCalc_run_46_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_75_1 : PLift (cut 46 75 2 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_75_1 : cut 46 75 2 1 = true := vizMemCalc_run_46_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_75_2 : PLift (cut 46 75 3 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_75_2 : cut 46 75 3 7 = true := vizMemCalc_run_46_75_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_75_3 : PLift (cut 46 75 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_75_3 : cut 46 75 10 6 = true := vizMemCalc_run_46_75_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_75_4 : PLift (rest 46 75 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_75_4 : rest 46 75 16 = true := vizMemCalc_run_46_75_4.down
theorem row_46_75 : Rows 46 75 76 := single (bind run_46_75_0 (bind run_46_75_1 (bind run_46_75_2 (bind run_46_75_3 run_46_75_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_30_0 : PLift (cut 47 30 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_30_0 : cut 47 30 0 17 = true := vizMemCalc_run_47_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_30_1 : PLift (rest 47 30 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_30_1 : rest 47 30 17 = true := vizMemCalc_run_47_30_1.down
theorem row_47_30 : Rows 47 30 31 := single (bind run_47_30_0 run_47_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_62_0 : PLift (cut 47 62 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_62_0 : cut 47 62 0 30 = true := vizMemCalc_run_47_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_62_1 : PLift (rest 47 62 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_62_1 : rest 47 62 30 = true := vizMemCalc_run_47_62_1.down
theorem row_47_62 : Rows 47 62 63 := single (bind run_47_62_0 run_47_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_94 : PLift (many 48 94 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_94 : many 48 94 3 = true := vizMemCalc_run_48_94.down
theorem row_48_94 : Rows 48 94 97 := block run_48_94

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_14_0 : PLift (rest 49 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_14_0 : rest 49 14 0 = true := vizMemCalc_run_49_14_0.down
theorem row_49_14 : Rows 49 14 15 := single run_49_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_65_0 : PLift (rest 49 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_65_0 : rest 49 65 0 = true := vizMemCalc_run_49_65_0.down
theorem row_49_65 : Rows 49 65 66 := single run_49_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_110_0 : PLift (rest 49 110 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_110_0 : rest 49 110 0 = true := vizMemCalc_run_49_110_0.down
theorem row_49_110 : Rows 49 110 111 := single run_49_110_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_117_0 : PLift (cut 49 117 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_117_0 : cut 49 117 0 4 = true := vizMemCalc_run_49_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_117_1 : PLift (cut 49 117 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_117_1 : cut 49 117 4 4 = true := vizMemCalc_run_49_117_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_117_2 : PLift (rest 49 117 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_117_2 : rest 49 117 8 = true := vizMemCalc_run_49_117_2.down
theorem row_49_117 : Rows 49 117 118 := single (bind run_49_117_0 (bind run_49_117_1 run_49_117_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_96_0 : PLift (cut 50 96 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_96_0 : cut 50 96 0 6 = true := vizMemCalc_run_50_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_96_1 : PLift (rest 50 96 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_96_1 : rest 50 96 6 = true := vizMemCalc_run_50_96_1.down
theorem row_50_96 : Rows 50 96 97 := single (bind run_50_96_0 run_50_96_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_84 : PLift (many 51 84 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_84 : many 51 84 5 = true := vizMemCalc_run_51_84.down
theorem row_51_84 : Rows 51 84 89 := block run_51_84

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_106_0 : PLift (rest 51 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_106_0 : rest 51 106 0 = true := vizMemCalc_run_51_106_0.down
theorem row_51_106 : Rows 51 106 107 := single run_51_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_50_0 : PLift (rest 54 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_50_0 : rest 54 50 0 = true := vizMemCalc_run_54_50_0.down
theorem row_54_50 : Rows 54 50 51 := single run_54_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_44_0 : PLift (cut 58 44 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_44_0 : cut 58 44 0 34 = true := vizMemCalc_run_58_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_44_1 : PLift (rest 58 44 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_44_1 : rest 58 44 34 = true := vizMemCalc_run_58_44_1.down
theorem row_58_44 : Rows 58 44 45 := single (bind run_58_44_0 run_58_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_63_0 : PLift (cut 58 63 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_63_0 : cut 58 63 0 17 = true := vizMemCalc_run_58_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_63_1 : PLift (rest 58 63 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_63_1 : rest 58 63 17 = true := vizMemCalc_run_58_63_1.down
theorem row_58_63 : Rows 58 63 64 := single (bind run_58_63_0 run_58_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_95 : PLift (many 58 95 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_58_95 : many 58 95 2 = true := vizMemCalc_run_58_95.down
theorem row_58_95 : Rows 58 95 97 := block run_58_95

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_10_0 : PLift (cut 59 10 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_10_0 : cut 59 10 0 22 = true := vizMemCalc_run_59_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_10_1 : PLift (rest 59 10 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_10_1 : rest 59 10 22 = true := vizMemCalc_run_59_10_1.down
theorem row_59_10 : Rows 59 10 11 := single (bind run_59_10_0 run_59_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_40_0 : PLift (rest 62 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_40_0 : rest 62 40 0 = true := vizMemCalc_run_62_40_0.down
theorem row_62_40 : Rows 62 40 41 := single run_62_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_7_0 : PLift (cut 67 7 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_7_0 : cut 67 7 0 6 = true := vizMemCalc_run_67_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_7_1 : PLift (rest 67 7 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_7_1 : rest 67 7 6 = true := vizMemCalc_run_67_7_1.down
theorem row_67_7 : Rows 67 7 8 := single (bind run_67_7_0 run_67_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_39_0 : PLift (cut 67 39 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_39_0 : cut 67 39 0 6 = true := vizMemCalc_run_67_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_39_1 : PLift (rest 67 39 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_39_1 : rest 67 39 6 = true := vizMemCalc_run_67_39_1.down
theorem row_67_39 : Rows 67 39 40 := single (bind run_67_39_0 run_67_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_57_0 : PLift (rest 69 57 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_57_0 : rest 69 57 0 = true := vizMemCalc_run_69_57_0.down
theorem row_69_57 : Rows 69 57 58 := single run_69_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_83_0 : PLift (cut 69 83 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_83_0 : cut 69 83 0 10 = true := vizMemCalc_run_69_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_83_1 : PLift (cut 69 83 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_83_1 : cut 69 83 10 10 = true := vizMemCalc_run_69_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_83_2 : PLift (rest 69 83 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_83_2 : rest 69 83 20 = true := vizMemCalc_run_69_83_2.down
theorem row_69_83 : Rows 69 83 84 := single (bind run_69_83_0 (bind run_69_83_1 run_69_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_45_0 : PLift (cut 70 45 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_45_0 : cut 70 45 0 13 = true := vizMemCalc_run_70_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_45_1 : PLift (cut 70 45 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_45_1 : cut 70 45 13 10 = true := vizMemCalc_run_70_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_45_2 : PLift (cut 70 45 23 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_45_2 : cut 70 45 23 1 = true := vizMemCalc_run_70_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_45_3 : PLift (cut 70 45 24 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_45_3 : cut 70 45 24 1 = true := vizMemCalc_run_70_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_45_4 : PLift (cut 70 45 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_45_4 : cut 70 45 25 8 = true := vizMemCalc_run_70_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_45_5 : PLift (rest 70 45 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_45_5 : rest 70 45 33 = true := vizMemCalc_run_70_45_5.down
theorem row_70_45 : Rows 70 45 46 := single (bind run_70_45_0 (bind run_70_45_1 (bind run_70_45_2 (bind run_70_45_3 (bind run_70_45_4 run_70_45_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_35_0 : PLift (cut 72 35 0 40 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_35_0 : cut 72 35 0 40 = true := vizMemCalc_run_72_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_35_1 : PLift (rest 72 35 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_35_1 : rest 72 35 40 = true := vizMemCalc_run_72_35_1.down
theorem row_72_35 : Rows 72 35 36 := single (bind run_72_35_0 run_72_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_55_0 : PLift (cut 72 55 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_55_0 : cut 72 55 0 20 = true := vizMemCalc_run_72_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_55_1 : PLift (cut 72 55 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_55_1 : cut 72 55 20 13 = true := vizMemCalc_run_72_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_55_2 : PLift (rest 72 55 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_55_2 : rest 72 55 33 = true := vizMemCalc_run_72_55_2.down
theorem row_72_55 : Rows 72 55 56 := single (bind run_72_55_0 (bind run_72_55_1 run_72_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_86_0 : PLift (cut 72 86 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_86_0 : cut 72 86 0 11 = true := vizMemCalc_run_72_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_86_1 : PLift (cut 72 86 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_86_1 : cut 72 86 11 9 = true := vizMemCalc_run_72_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_86_2 : PLift (rest 72 86 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_86_2 : rest 72 86 20 = true := vizMemCalc_run_72_86_2.down
theorem row_72_86 : Rows 72 86 87 := single (bind run_72_86_0 (bind run_72_86_1 run_72_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_30_0 : PLift (cut 76 30 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_30_0 : cut 76 30 0 9 = true := vizMemCalc_run_76_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_30_1 : PLift (cut 76 30 9 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_30_1 : cut 76 30 9 14 = true := vizMemCalc_run_76_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_30_2 : PLift (rest 76 30 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_30_2 : rest 76 30 23 = true := vizMemCalc_run_76_30_2.down
theorem row_76_30 : Rows 76 30 31 := single (bind run_76_30_0 (bind run_76_30_1 run_76_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_72_0 : PLift (cut 76 72 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_72_0 : cut 76 72 0 14 = true := vizMemCalc_run_76_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_72_1 : PLift (cut 76 72 14 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_72_1 : cut 76 72 14 3 = true := vizMemCalc_run_76_72_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_72_2 : PLift (rest 76 72 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_72_2 : rest 76 72 17 = true := vizMemCalc_run_76_72_2.down
theorem row_76_72 : Rows 76 72 73 := single (bind run_76_72_0 (bind run_76_72_1 run_76_72_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_16 : PLift (many 78 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_78_16 : many 78 16 2 = true := vizMemCalc_run_78_16.down
theorem row_78_16 : Rows 78 16 18 := block run_78_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_25_0 : PLift (cut 78 25 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_25_0 : cut 78 25 0 7 = true := vizMemCalc_run_78_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_25_1 : PLift (cut 78 25 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_25_1 : cut 78 25 7 4 = true := vizMemCalc_run_78_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_25_2 : PLift (rest 78 25 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_25_2 : rest 78 25 11 = true := vizMemCalc_run_78_25_2.down
theorem row_78_25 : Rows 78 25 26 := single (bind run_78_25_0 (bind run_78_25_1 run_78_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_12 : PLift (many 79 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_12 : many 79 12 2 = true := vizMemCalc_run_79_12.down
theorem row_79_12 : Rows 79 12 14 := block run_79_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_23_0 : PLift (rest 80 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_23_0 : rest 80 23 0 = true := vizMemCalc_run_80_23_0.down
theorem row_80_23 : Rows 80 23 24 := single run_80_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_31_0 : PLift (cut 80 31 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_31_0 : cut 80 31 0 16 = true := vizMemCalc_run_80_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_31_1 : PLift (cut 80 31 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_31_1 : cut 80 31 16 1 = true := vizMemCalc_run_80_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_31_2 : PLift (cut 80 31 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_31_2 : cut 80 31 17 6 = true := vizMemCalc_run_80_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_31_3 : PLift (cut 80 31 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_31_3 : cut 80 31 23 11 = true := vizMemCalc_run_80_31_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_31_4 : PLift (rest 80 31 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_31_4 : rest 80 31 34 = true := vizMemCalc_run_80_31_4.down
theorem row_80_31 : Rows 80 31 32 := single (bind run_80_31_0 (bind run_80_31_1 (bind run_80_31_2 (bind run_80_31_3 run_80_31_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_36_0 : PLift (cut 80 36 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_36_0 : cut 80 36 0 20 = true := vizMemCalc_run_80_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_36_1 : PLift (rest 80 36 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_36_1 : rest 80 36 20 = true := vizMemCalc_run_80_36_1.down
theorem row_80_36 : Rows 80 36 37 := single (bind run_80_36_0 run_80_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_84 : PLift (many 81 84 22 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_84 : many 81 84 22 = true := vizMemCalc_run_81_84.down
theorem row_81_84 : Rows 81 84 106 := block run_81_84

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_16 : PLift (many 84 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_16 : many 84 16 2 = true := vizMemCalc_run_84_16.down
theorem row_84_16 : Rows 84 16 18 := block run_84_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_25_0 : PLift (cut 84 25 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_25_0 : cut 84 25 0 22 = true := vizMemCalc_run_84_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_25_1 : PLift (cut 84 25 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_25_1 : cut 84 25 22 10 = true := vizMemCalc_run_84_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_25_2 : PLift (rest 84 25 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_25_2 : rest 84 25 32 = true := vizMemCalc_run_84_25_2.down
theorem row_84_25 : Rows 84 25 26 := single (bind run_84_25_0 (bind run_84_25_1 run_84_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_94_0 : PLift (rest 84 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_94_0 : rest 84 94 0 = true := vizMemCalc_run_84_94_0.down
theorem row_84_94 : Rows 84 94 95 := single run_84_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_23_0 : PLift (cut 85 23 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_23_0 : cut 85 23 0 5 = true := vizMemCalc_run_85_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_23_1 : PLift (cut 85 23 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_23_1 : cut 85 23 5 2 = true := vizMemCalc_run_85_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_23_2 : PLift (rest 85 23 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_23_2 : rest 85 23 7 = true := vizMemCalc_run_85_23_2.down
theorem row_85_23 : Rows 85 23 24 := single (bind run_85_23_0 (bind run_85_23_1 run_85_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_48_0 : PLift (cut 87 48 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_48_0 : cut 87 48 0 28 = true := vizMemCalc_run_87_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_48_1 : PLift (rest 87 48 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_48_1 : rest 87 48 28 = true := vizMemCalc_run_87_48_1.down
theorem row_87_48 : Rows 87 48 49 := single (bind run_87_48_0 run_87_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_21_0 : PLift (cut 88 21 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_21_0 : cut 88 21 0 21 = true := vizMemCalc_run_88_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_21_1 : PLift (rest 88 21 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_21_1 : rest 88 21 21 = true := vizMemCalc_run_88_21_1.down
theorem row_88_21 : Rows 88 21 22 := single (bind run_88_21_0 run_88_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_68_0 : PLift (rest 88 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_68_0 : rest 88 68 0 = true := vizMemCalc_run_88_68_0.down
theorem row_88_68 : Rows 88 68 69 := single run_88_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_115_0 : PLift (cut 88 115 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_115_0 : cut 88 115 0 9 = true := vizMemCalc_run_88_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_115_1 : PLift (rest 88 115 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_115_1 : rest 88 115 9 = true := vizMemCalc_run_88_115_1.down
theorem row_88_115 : Rows 88 115 116 := single (bind run_88_115_0 run_88_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_116_0 : PLift (cut 88 116 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_116_0 : cut 88 116 0 10 = true := vizMemCalc_run_88_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_116_1 : PLift (rest 88 116 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_116_1 : rest 88 116 10 = true := vizMemCalc_run_88_116_1.down
theorem row_88_116 : Rows 88 116 117 := single (bind run_88_116_0 run_88_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_40_0 : PLift (cut 89 40 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_40_0 : cut 89 40 0 19 = true := vizMemCalc_run_89_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_40_1 : PLift (cut 89 40 19 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_40_1 : cut 89 40 19 14 = true := vizMemCalc_run_89_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_40_2 : PLift (cut 89 40 33 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_40_2 : cut 89 40 33 1 = true := vizMemCalc_run_89_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_40_3 : PLift (rest 89 40 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_40_3 : rest 89 40 34 = true := vizMemCalc_run_89_40_3.down
theorem row_89_40 : Rows 89 40 41 := single (bind run_89_40_0 (bind run_89_40_1 (bind run_89_40_2 run_89_40_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_28_0 : PLift (cut 90 28 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_28_0 : cut 90 28 0 24 = true := vizMemCalc_run_90_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_28_1 : PLift (cut 90 28 24 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_28_1 : cut 90 28 24 9 = true := vizMemCalc_run_90_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_28_2 : PLift (cut 90 28 33 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_28_2 : cut 90 28 33 4 = true := vizMemCalc_run_90_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_28_3 : PLift (cut 90 28 37 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_28_3 : cut 90 28 37 6 = true := vizMemCalc_run_90_28_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_28_4 : PLift (rest 90 28 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_28_4 : rest 90 28 43 = true := vizMemCalc_run_90_28_4.down
theorem row_90_28 : Rows 90 28 29 := single (bind run_90_28_0 (bind run_90_28_1 (bind run_90_28_2 (bind run_90_28_3 run_90_28_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_104_0 : PLift (cut 90 104 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_104_0 : cut 90 104 0 5 = true := vizMemCalc_run_90_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_104_1 : PLift (rest 90 104 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_104_1 : rest 90 104 5 = true := vizMemCalc_run_90_104_1.down
theorem row_90_104 : Rows 90 104 105 := single (bind run_90_104_0 run_90_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_117_0 : PLift (cut 90 117 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_117_0 : cut 90 117 0 12 = true := vizMemCalc_run_90_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_117_1 : PLift (rest 90 117 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_117_1 : rest 90 117 12 = true := vizMemCalc_run_90_117_1.down
theorem row_90_117 : Rows 90 117 118 := single (bind run_90_117_0 run_90_117_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_17_0 : PLift (rest 93 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_17_0 : rest 93 17 0 = true := vizMemCalc_run_93_17_0.down
theorem row_93_17 : Rows 93 17 18 := single run_93_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_56_0 : PLift (cut 97 56 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_56_0 : cut 97 56 0 12 = true := vizMemCalc_run_97_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_56_1 : PLift (cut 97 56 12 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_56_1 : cut 97 56 12 13 = true := vizMemCalc_run_97_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_56_2 : PLift (rest 97 56 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_56_2 : rest 97 56 25 = true := vizMemCalc_run_97_56_2.down
theorem row_97_56 : Rows 97 56 57 := single (bind run_97_56_0 (bind run_97_56_1 run_97_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_63_0 : PLift (rest 98 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_63_0 : rest 98 63 0 = true := vizMemCalc_run_98_63_0.down
theorem row_98_63 : Rows 98 63 64 := single run_98_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_7_0 : PLift (rest 100 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_7_0 : rest 100 7 0 = true := vizMemCalc_run_100_7_0.down
theorem row_100_7 : Rows 100 7 8 := single run_100_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_90_0 : PLift (cut 102 90 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_90_0 : cut 102 90 0 5 = true := vizMemCalc_run_102_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_90_1 : PLift (cut 102 90 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_90_1 : cut 102 90 5 6 = true := vizMemCalc_run_102_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_90_2 : PLift (cut 102 90 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_90_2 : cut 102 90 11 7 = true := vizMemCalc_run_102_90_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_90_3 : PLift (rest 102 90 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_90_3 : rest 102 90 18 = true := vizMemCalc_run_102_90_3.down
theorem row_102_90 : Rows 102 90 91 := single (bind run_102_90_0 (bind run_102_90_1 (bind run_102_90_2 run_102_90_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_2_0 : PLift (cut 105 2 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_2_0 : cut 105 2 0 19 = true := vizMemCalc_run_105_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_2_1 : PLift (cut 105 2 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_2_1 : cut 105 2 19 8 = true := vizMemCalc_run_105_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_2_2 : PLift (rest 105 2 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_2_2 : rest 105 2 27 = true := vizMemCalc_run_105_2_2.down
theorem row_105_2 : Rows 105 2 3 := single (bind run_105_2_0 (bind run_105_2_1 run_105_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_21_0 : PLift (cut 105 21 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_21_0 : cut 105 21 0 20 = true := vizMemCalc_run_105_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_21_1 : PLift (cut 105 21 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_21_1 : cut 105 21 20 12 = true := vizMemCalc_run_105_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_21_2 : PLift (rest 105 21 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_21_2 : rest 105 21 32 = true := vizMemCalc_run_105_21_2.down
theorem row_105_21 : Rows 105 21 22 := single (bind run_105_21_0 (bind run_105_21_1 run_105_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_0 : PLift (cut 105 50 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_0 : cut 105 50 0 16 = true := vizMemCalc_run_105_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_1 : PLift (cut 105 50 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_1 : cut 105 50 16 4 = true := vizMemCalc_run_105_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_2 : PLift (cut 105 50 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_2 : cut 105 50 20 1 = true := vizMemCalc_run_105_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_3 : PLift (cut 105 50 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_3 : cut 105 50 21 1 = true := vizMemCalc_run_105_50_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_4 : PLift (cut 105 50 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_4 : cut 105 50 22 3 = true := vizMemCalc_run_105_50_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_5 : PLift (cut 105 50 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_5 : cut 105 50 25 1 = true := vizMemCalc_run_105_50_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_6 : PLift (cut 105 50 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_6 : cut 105 50 26 4 = true := vizMemCalc_run_105_50_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_7 : PLift (cut 105 50 30 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_7 : cut 105 50 30 4 = true := vizMemCalc_run_105_50_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_8 : PLift (cut 105 50 34 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_50_8 : cut 105 50 34 4 = true := vizMemCalc_run_105_50_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_50_9 : PLift (rest 105 50 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_50_9 : rest 105 50 38 = true := vizMemCalc_run_105_50_9.down
theorem row_105_50 : Rows 105 50 51 := single (bind run_105_50_0 (bind run_105_50_1 (bind run_105_50_2 (bind run_105_50_3 (bind run_105_50_4 (bind run_105_50_5 (bind run_105_50_6 (bind run_105_50_7 (bind run_105_50_8 run_105_50_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_97_0 : PLift (cut 105 97 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_97_0 : cut 105 97 0 10 = true := vizMemCalc_run_105_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_97_1 : PLift (rest 105 97 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_97_1 : rest 105 97 10 = true := vizMemCalc_run_105_97_1.down
theorem row_105_97 : Rows 105 97 98 := single (bind run_105_97_0 run_105_97_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_39_0 : PLift (rest 109 39 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_39_0 : rest 109 39 0 = true := vizMemCalc_run_109_39_0.down
theorem row_109_39 : Rows 109 39 40 := single run_109_39_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_2 : PLift (many 115 2 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_2 : many 115 2 2 = true := vizMemCalc_run_115_2.down
theorem row_115_2 : Rows 115 2 4 := block run_115_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_58_0 : PLift (cut 118 58 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_58_0 : cut 118 58 0 15 = true := vizMemCalc_run_118_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_58_1 : PLift (cut 118 58 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_58_1 : cut 118 58 15 4 = true := vizMemCalc_run_118_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_58_2 : PLift (cut 118 58 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_58_2 : cut 118 58 19 5 = true := vizMemCalc_run_118_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_58_3 : PLift (cut 118 58 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_58_3 : cut 118 58 24 4 = true := vizMemCalc_run_118_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_58_4 : PLift (rest 118 58 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_58_4 : rest 118 58 28 = true := vizMemCalc_run_118_58_4.down
theorem row_118_58 : Rows 118 58 59 := single (bind run_118_58_0 (bind run_118_58_1 (bind run_118_58_2 (bind run_118_58_3 run_118_58_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_99_0 : PLift (cut 118 99 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_99_0 : cut 118 99 0 7 = true := vizMemCalc_run_118_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_99_1 : PLift (rest 118 99 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_99_1 : rest 118 99 7 = true := vizMemCalc_run_118_99_1.down
theorem row_118_99 : Rows 118 99 100 := single (bind run_118_99_0 run_118_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_96_0 : PLift (cut 119 96 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_96_0 : cut 119 96 0 18 = true := vizMemCalc_run_119_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_96_1 : PLift (cut 119 96 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_96_1 : cut 119 96 18 6 = true := vizMemCalc_run_119_96_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_96_2 : PLift (rest 119 96 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_96_2 : rest 119 96 24 = true := vizMemCalc_run_119_96_2.down
theorem row_119_96 : Rows 119 96 97 := single (bind run_119_96_0 (bind run_119_96_1 run_119_96_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_99_0 : PLift (rest 119 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_99_0 : rest 119 99 0 = true := vizMemCalc_run_119_99_0.down
theorem row_119_99 : Rows 119 99 100 := single run_119_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_105_0 : PLift (cut 119 105 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_105_0 : cut 119 105 0 6 = true := vizMemCalc_run_119_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_105_1 : PLift (rest 119 105 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_105_1 : rest 119 105 6 = true := vizMemCalc_run_119_105_1.down
theorem row_119_105 : Rows 119 105 106 := single (bind run_119_105_0 run_119_105_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_47_0 : PLift (cut 122 47 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_47_0 : cut 122 47 0 13 = true := vizMemCalc_run_122_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_47_1 : PLift (rest 122 47 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_47_1 : rest 122 47 13 = true := vizMemCalc_run_122_47_1.down
theorem row_122_47 : Rows 122 47 48 := single (bind run_122_47_0 run_122_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_82_0 : PLift (cut 125 82 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_82_0 : cut 125 82 0 14 = true := vizMemCalc_run_125_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_82_1 : PLift (cut 125 82 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_82_1 : cut 125 82 14 7 = true := vizMemCalc_run_125_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_82_2 : PLift (rest 125 82 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_82_2 : rest 125 82 21 = true := vizMemCalc_run_125_82_2.down
theorem row_125_82 : Rows 125 82 83 := single (bind run_125_82_0 (bind run_125_82_1 run_125_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_99_0 : PLift (rest 125 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_99_0 : rest 125 99 0 = true := vizMemCalc_run_125_99_0.down
theorem row_125_99 : Rows 125 99 100 := single run_125_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_56_0 : PLift (rest 127 56 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_56_0 : rest 127 56 0 = true := vizMemCalc_run_127_56_0.down
theorem row_127_56 : Rows 127 56 57 := single run_127_56_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_66_0 : PLift (rest 127 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_66_0 : rest 127 66 0 = true := vizMemCalc_run_127_66_0.down
theorem row_127_66 : Rows 127 66 67 := single run_127_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_69 : PLift (many 127 69 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_69 : many 127 69 3 = true := vizMemCalc_run_127_69.down
theorem row_127_69 : Rows 127 69 72 := block run_127_69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_23_0 : PLift (cut 128 23 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_23_0 : cut 128 23 0 6 = true := vizMemCalc_run_128_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_23_1 : PLift (cut 128 23 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_23_1 : cut 128 23 6 6 = true := vizMemCalc_run_128_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_23_2 : PLift (cut 128 23 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_23_2 : cut 128 23 12 3 = true := vizMemCalc_run_128_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_23_3 : PLift (rest 128 23 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_23_3 : rest 128 23 15 = true := vizMemCalc_run_128_23_3.down
theorem row_128_23 : Rows 128 23 24 := single (bind run_128_23_0 (bind run_128_23_1 (bind run_128_23_2 run_128_23_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_31_0 : PLift (cut 129 31 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_31_0 : cut 129 31 0 17 = true := vizMemCalc_run_129_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_31_1 : PLift (cut 129 31 17 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_31_1 : cut 129 31 17 14 = true := vizMemCalc_run_129_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_31_2 : PLift (rest 129 31 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_31_2 : rest 129 31 31 = true := vizMemCalc_run_129_31_2.down
theorem row_129_31 : Rows 129 31 32 := single (bind run_129_31_0 (bind run_129_31_1 run_129_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_57_0 : PLift (cut 129 57 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_57_0 : cut 129 57 0 4 = true := vizMemCalc_run_129_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_57_1 : PLift (cut 129 57 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_57_1 : cut 129 57 4 7 = true := vizMemCalc_run_129_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_57_2 : PLift (cut 129 57 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_57_2 : cut 129 57 11 6 = true := vizMemCalc_run_129_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_57_3 : PLift (cut 129 57 17 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_57_3 : cut 129 57 17 13 = true := vizMemCalc_run_129_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_57_4 : PLift (cut 129 57 30 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_57_4 : cut 129 57 30 5 = true := vizMemCalc_run_129_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_57_5 : PLift (cut 129 57 35 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_57_5 : cut 129 57 35 4 = true := vizMemCalc_run_129_57_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_57_6 : PLift (rest 129 57 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_57_6 : rest 129 57 39 = true := vizMemCalc_run_129_57_6.down
theorem row_129_57 : Rows 129 57 58 := single (bind run_129_57_0 (bind run_129_57_1 (bind run_129_57_2 (bind run_129_57_3 (bind run_129_57_4 (bind run_129_57_5 run_129_57_6))))))


end KTen.SupportBatch
