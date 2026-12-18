import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_2_0 : PLift (rest 11 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_11_2_0 : rest 11 2 0 = true := vizMemCalc_run_11_2_0.down
theorem row_11_2 : Rows 11 2 3 := single run_11_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_14_0 : PLift (cut 22 14 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_22_14_0 : cut 22 14 0 14 = true := vizMemCalc_run_22_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_14_1 : PLift (rest 22 14 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_22_14_1 : rest 22 14 14 = true := vizMemCalc_run_22_14_1.down
theorem row_22_14 : Rows 22 14 15 := single (bind run_22_14_0 run_22_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_20 : PLift (many 22 20 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_22_20 : many 22 20 4 = true := vizMemCalc_run_22_20.down
theorem row_22_20 : Rows 22 20 24 := block run_22_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_33 : PLift (many 23 33 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_33 : many 23 33 3 = true := vizMemCalc_run_23_33.down
theorem row_23_33 : Rows 23 33 36 := block run_23_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_36_0 : PLift (cut 27 36 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_36_0 : cut 27 36 0 16 = true := vizMemCalc_run_27_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_36_1 : PLift (rest 27 36 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_36_1 : rest 27 36 16 = true := vizMemCalc_run_27_36_1.down
theorem row_27_36 : Rows 27 36 37 := single (bind run_27_36_0 run_27_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_13_0 : PLift (cut 36 13 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_13_0 : cut 36 13 0 10 = true := vizMemCalc_run_36_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_13_1 : PLift (rest 36 13 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_13_1 : rest 36 13 10 = true := vizMemCalc_run_36_13_1.down
theorem row_36_13 : Rows 36 13 14 := single (bind run_36_13_0 run_36_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_22 : PLift (many 37 22 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_22 : many 37 22 4 = true := vizMemCalc_run_37_22.down
theorem row_37_22 : Rows 37 22 26 := block run_37_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_1_0 : PLift (rest 38 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_1_0 : rest 38 1 0 = true := vizMemCalc_run_38_1_0.down
theorem row_38_1 : Rows 38 1 2 := single run_38_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_17 : PLift (many 44 17 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_17 : many 44 17 2 = true := vizMemCalc_run_44_17.down
theorem row_44_17 : Rows 44 17 19 := block run_44_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_3 : PLift (many 45 3 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_3 : many 45 3 5 = true := vizMemCalc_run_45_3.down
theorem row_45_3 : Rows 45 3 8 := block run_45_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_38_0 : PLift (cut 45 38 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_38_0 : cut 45 38 0 12 = true := vizMemCalc_run_45_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_38_1 : PLift (cut 45 38 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_38_1 : cut 45 38 12 9 = true := vizMemCalc_run_45_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_38_2 : PLift (rest 45 38 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_38_2 : rest 45 38 21 = true := vizMemCalc_run_45_38_2.down
theorem row_45_38 : Rows 45 38 39 := single (bind run_45_38_0 (bind run_45_38_1 run_45_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_27_0 : PLift (rest 46 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_27_0 : rest 46 27 0 = true := vizMemCalc_run_46_27_0.down
theorem row_46_27 : Rows 46 27 28 := single run_46_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_12 : PLift (many 47 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_12 : many 47 12 2 = true := vizMemCalc_run_47_12.down
theorem row_47_12 : Rows 47 12 14 := block run_47_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_37_0 : PLift (cut 48 37 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_37_0 : cut 48 37 0 19 = true := vizMemCalc_run_48_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_37_1 : PLift (rest 48 37 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_37_1 : rest 48 37 19 = true := vizMemCalc_run_48_37_1.down
theorem row_48_37 : Rows 48 37 38 := single (bind run_48_37_0 run_48_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_4_0 : PLift (rest 49 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_4_0 : rest 49 4 0 = true := vizMemCalc_run_49_4_0.down
theorem row_49_4 : Rows 49 4 5 := single run_49_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_79_0 : PLift (cut 49 79 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_79_0 : cut 49 79 0 11 = true := vizMemCalc_run_49_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_79_1 : PLift (rest 49 79 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_79_1 : rest 49 79 11 = true := vizMemCalc_run_49_79_1.down
theorem row_49_79 : Rows 49 79 80 := single (bind run_49_79_0 run_49_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_75_0 : PLift (cut 50 75 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_75_0 : cut 50 75 0 20 = true := vizMemCalc_run_50_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_75_1 : PLift (rest 50 75 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_75_1 : rest 50 75 20 = true := vizMemCalc_run_50_75_1.down
theorem row_50_75 : Rows 50 75 76 := single (bind run_50_75_0 run_50_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_83_0 : PLift (cut 50 83 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_83_0 : cut 50 83 0 9 = true := vizMemCalc_run_50_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_83_1 : PLift (cut 50 83 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_83_1 : cut 50 83 9 10 = true := vizMemCalc_run_50_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_83_2 : PLift (rest 50 83 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_83_2 : rest 50 83 19 = true := vizMemCalc_run_50_83_2.down
theorem row_50_83 : Rows 50 83 84 := single (bind run_50_83_0 (bind run_50_83_1 run_50_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_102_0 : PLift (rest 51 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_102_0 : rest 51 102 0 = true := vizMemCalc_run_51_102_0.down
theorem row_51_102 : Rows 51 102 103 := single run_51_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_3_0 : PLift (rest 52 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_3_0 : rest 52 3 0 = true := vizMemCalc_run_52_3_0.down
theorem row_52_3 : Rows 52 3 4 := single run_52_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_35_0 : PLift (cut 55 35 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_35_0 : cut 55 35 0 14 = true := vizMemCalc_run_55_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_35_1 : PLift (rest 55 35 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_35_1 : rest 55 35 14 = true := vizMemCalc_run_55_35_1.down
theorem row_55_35 : Rows 55 35 36 := single (bind run_55_35_0 run_55_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_102_0 : PLift (cut 55 102 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_102_0 : cut 55 102 0 4 = true := vizMemCalc_run_55_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_102_1 : PLift (cut 55 102 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_102_1 : cut 55 102 4 2 = true := vizMemCalc_run_55_102_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_102_2 : PLift (cut 55 102 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_102_2 : cut 55 102 6 4 = true := vizMemCalc_run_55_102_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_102_3 : PLift (rest 55 102 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_102_3 : rest 55 102 10 = true := vizMemCalc_run_55_102_3.down
theorem row_55_102 : Rows 55 102 103 := single (bind run_55_102_0 (bind run_55_102_1 (bind run_55_102_2 run_55_102_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_80_0 : PLift (cut 59 80 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_80_0 : cut 59 80 0 11 = true := vizMemCalc_run_59_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_80_1 : PLift (cut 59 80 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_80_1 : cut 59 80 11 11 = true := vizMemCalc_run_59_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_80_2 : PLift (rest 59 80 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_80_2 : rest 59 80 22 = true := vizMemCalc_run_59_80_2.down
theorem row_59_80 : Rows 59 80 81 := single (bind run_59_80_0 (bind run_59_80_1 run_59_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_70 : PLift (many 63 70 14 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_70 : many 63 70 14 = true := vizMemCalc_run_63_70.down
theorem row_63_70 : Rows 63 70 84 := block run_63_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_26 : PLift (many 65 26 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_26 : many 65 26 3 = true := vizMemCalc_run_65_26.down
theorem row_65_26 : Rows 65 26 29 := block run_65_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_57_0 : PLift (cut 67 57 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_57_0 : cut 67 57 0 2 = true := vizMemCalc_run_67_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_57_1 : PLift (cut 67 57 2 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_57_1 : cut 67 57 2 1 = true := vizMemCalc_run_67_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_57_2 : PLift (rest 67 57 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_57_2 : rest 67 57 3 = true := vizMemCalc_run_67_57_2.down
theorem row_67_57 : Rows 67 57 58 := single (bind run_67_57_0 (bind run_67_57_1 run_67_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_13 : PLift (many 69 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_13 : many 69 13 2 = true := vizMemCalc_run_69_13.down
theorem row_69_13 : Rows 69 13 15 := block run_69_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_54_0 : PLift (cut 69 54 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_54_0 : cut 69 54 0 15 = true := vizMemCalc_run_69_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_54_1 : PLift (cut 69 54 15 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_54_1 : cut 69 54 15 13 = true := vizMemCalc_run_69_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_54_2 : PLift (rest 69 54 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_54_2 : rest 69 54 28 = true := vizMemCalc_run_69_54_2.down
theorem row_69_54 : Rows 69 54 55 := single (bind run_69_54_0 (bind run_69_54_1 run_69_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_61_0 : PLift (cut 69 61 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_61_0 : cut 69 61 0 16 = true := vizMemCalc_run_69_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_61_1 : PLift (rest 69 61 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_61_1 : rest 69 61 16 = true := vizMemCalc_run_69_61_1.down
theorem row_69_61 : Rows 69 61 62 := single (bind run_69_61_0 run_69_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_48_0 : PLift (rest 70 48 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_48_0 : rest 70 48 0 = true := vizMemCalc_run_70_48_0.down
theorem row_70_48 : Rows 70 48 49 := single run_70_48_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_84_0 : PLift (cut 70 84 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_84_0 : cut 70 84 0 13 = true := vizMemCalc_run_70_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_84_1 : PLift (cut 70 84 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_84_1 : cut 70 84 13 9 = true := vizMemCalc_run_70_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_84_2 : PLift (rest 70 84 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_84_2 : rest 70 84 22 = true := vizMemCalc_run_70_84_2.down
theorem row_70_84 : Rows 70 84 85 := single (bind run_70_84_0 (bind run_70_84_1 run_70_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_118_0 : PLift (cut 72 118 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_118_0 : cut 72 118 0 7 = true := vizMemCalc_run_72_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_118_1 : PLift (rest 72 118 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_118_1 : rest 72 118 7 = true := vizMemCalc_run_72_118_1.down
theorem row_72_118 : Rows 72 118 119 := single (bind run_72_118_0 run_72_118_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_8_0 : PLift (cut 74 8 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_8_0 : cut 74 8 0 18 = true := vizMemCalc_run_74_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_8_1 : PLift (rest 74 8 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_8_1 : rest 74 8 18 = true := vizMemCalc_run_74_8_1.down
theorem row_74_8 : Rows 74 8 9 := single (bind run_74_8_0 run_74_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_100_0 : PLift (cut 74 100 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_100_0 : cut 74 100 0 6 = true := vizMemCalc_run_74_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_100_1 : PLift (rest 74 100 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_100_1 : rest 74 100 6 = true := vizMemCalc_run_74_100_1.down
theorem row_74_100 : Rows 74 100 101 := single (bind run_74_100_0 run_74_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_0 : PLift (cut 75 37 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_0 : cut 75 37 0 10 = true := vizMemCalc_run_75_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_1 : PLift (cut 75 37 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_1 : cut 75 37 10 4 = true := vizMemCalc_run_75_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_2 : PLift (cut 75 37 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_2 : cut 75 37 14 6 = true := vizMemCalc_run_75_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_3 : PLift (cut 75 37 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_3 : cut 75 37 20 2 = true := vizMemCalc_run_75_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_4 : PLift (cut 75 37 22 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_4 : cut 75 37 22 2 = true := vizMemCalc_run_75_37_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_5 : PLift (cut 75 37 24 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_5 : cut 75 37 24 2 = true := vizMemCalc_run_75_37_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_6 : PLift (cut 75 37 26 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_6 : cut 75 37 26 2 = true := vizMemCalc_run_75_37_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_7 : PLift (cut 75 37 28 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_7 : cut 75 37 28 3 = true := vizMemCalc_run_75_37_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_8 : PLift (cut 75 37 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_37_8 : cut 75 37 31 1 = true := vizMemCalc_run_75_37_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_37_9 : PLift (rest 75 37 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_37_9 : rest 75 37 32 = true := vizMemCalc_run_75_37_9.down
theorem row_75_37 : Rows 75 37 38 := single (bind run_75_37_0 (bind run_75_37_1 (bind run_75_37_2 (bind run_75_37_3 (bind run_75_37_4 (bind run_75_37_5 (bind run_75_37_6 (bind run_75_37_7 (bind run_75_37_8 run_75_37_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_32_0 : PLift (rest 76 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_32_0 : rest 76 32 0 = true := vizMemCalc_run_76_32_0.down
theorem row_76_32 : Rows 76 32 33 := single run_76_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_37_0 : PLift (cut 80 37 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_37_0 : cut 80 37 0 12 = true := vizMemCalc_run_80_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_37_1 : PLift (cut 80 37 12 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_37_1 : cut 80 37 12 18 = true := vizMemCalc_run_80_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_37_2 : PLift (rest 80 37 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_37_2 : rest 80 37 30 = true := vizMemCalc_run_80_37_2.down
theorem row_80_37 : Rows 80 37 38 := single (bind run_80_37_0 (bind run_80_37_1 run_80_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_26_0 : PLift (cut 82 26 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_26_0 : cut 82 26 0 13 = true := vizMemCalc_run_82_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_26_1 : PLift (cut 82 26 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_26_1 : cut 82 26 13 7 = true := vizMemCalc_run_82_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_26_2 : PLift (cut 82 26 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_26_2 : cut 82 26 20 13 = true := vizMemCalc_run_82_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_26_3 : PLift (rest 82 26 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_26_3 : rest 82 26 33 = true := vizMemCalc_run_82_26_3.down
theorem row_82_26 : Rows 82 26 27 := single (bind run_82_26_0 (bind run_82_26_1 (bind run_82_26_2 run_82_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_100_0 : PLift (cut 82 100 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_100_0 : cut 82 100 0 6 = true := vizMemCalc_run_82_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_100_1 : PLift (cut 82 100 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_100_1 : cut 82 100 6 3 = true := vizMemCalc_run_82_100_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_100_2 : PLift (rest 82 100 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_100_2 : rest 82 100 9 = true := vizMemCalc_run_82_100_2.down
theorem row_82_100 : Rows 82 100 101 := single (bind run_82_100_0 (bind run_82_100_1 run_82_100_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_10_0 : PLift (cut 85 10 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_10_0 : cut 85 10 0 5 = true := vizMemCalc_run_85_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_10_1 : PLift (cut 85 10 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_10_1 : cut 85 10 5 2 = true := vizMemCalc_run_85_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_10_2 : PLift (cut 85 10 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_10_2 : cut 85 10 7 1 = true := vizMemCalc_run_85_10_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_10_3 : PLift (rest 85 10 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_10_3 : rest 85 10 8 = true := vizMemCalc_run_85_10_3.down
theorem row_85_10 : Rows 85 10 11 := single (bind run_85_10_0 (bind run_85_10_1 (bind run_85_10_2 run_85_10_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_17_0 : PLift (cut 85 17 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_17_0 : cut 85 17 0 12 = true := vizMemCalc_run_85_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_17_1 : PLift (rest 85 17 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_17_1 : rest 85 17 12 = true := vizMemCalc_run_85_17_1.down
theorem row_85_17 : Rows 85 17 18 := single (bind run_85_17_0 run_85_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_31_0 : PLift (cut 85 31 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_31_0 : cut 85 31 0 3 = true := vizMemCalc_run_85_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_31_1 : PLift (rest 85 31 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_31_1 : rest 85 31 3 = true := vizMemCalc_run_85_31_1.down
theorem row_85_31 : Rows 85 31 32 := single (bind run_85_31_0 run_85_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_6_0 : PLift (rest 86 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_6_0 : rest 86 6 0 = true := vizMemCalc_run_86_6_0.down
theorem row_86_6 : Rows 86 6 7 := single run_86_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_29_0 : PLift (rest 86 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_29_0 : rest 86 29 0 = true := vizMemCalc_run_86_29_0.down
theorem row_86_29 : Rows 86 29 30 := single run_86_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_39_0 : PLift (cut 86 39 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_39_0 : cut 86 39 0 11 = true := vizMemCalc_run_86_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_39_1 : PLift (rest 86 39 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_39_1 : rest 86 39 11 = true := vizMemCalc_run_86_39_1.down
theorem row_86_39 : Rows 86 39 40 := single (bind run_86_39_0 run_86_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_35_0 : PLift (cut 88 35 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_35_0 : cut 88 35 0 10 = true := vizMemCalc_run_88_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_35_1 : PLift (cut 88 35 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_35_1 : cut 88 35 10 12 = true := vizMemCalc_run_88_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_35_2 : PLift (cut 88 35 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_35_2 : cut 88 35 22 4 = true := vizMemCalc_run_88_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_35_3 : PLift (cut 88 35 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_35_3 : cut 88 35 26 6 = true := vizMemCalc_run_88_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_35_4 : PLift (cut 88 35 32 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_35_4 : cut 88 35 32 9 = true := vizMemCalc_run_88_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_35_5 : PLift (rest 88 35 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_35_5 : rest 88 35 41 = true := vizMemCalc_run_88_35_5.down
theorem row_88_35 : Rows 88 35 36 := single (bind run_88_35_0 (bind run_88_35_1 (bind run_88_35_2 (bind run_88_35_3 (bind run_88_35_4 run_88_35_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_44_0 : PLift (cut 88 44 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_44_0 : cut 88 44 0 15 = true := vizMemCalc_run_88_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_44_1 : PLift (cut 88 44 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_44_1 : cut 88 44 15 14 = true := vizMemCalc_run_88_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_44_2 : PLift (cut 88 44 29 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_44_2 : cut 88 44 29 14 = true := vizMemCalc_run_88_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_44_3 : PLift (rest 88 44 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_44_3 : rest 88 44 43 = true := vizMemCalc_run_88_44_3.down
theorem row_88_44 : Rows 88 44 45 := single (bind run_88_44_0 (bind run_88_44_1 (bind run_88_44_2 run_88_44_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_51_0 : PLift (cut 88 51 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_51_0 : cut 88 51 0 35 = true := vizMemCalc_run_88_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_51_1 : PLift (rest 88 51 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_51_1 : rest 88 51 35 = true := vizMemCalc_run_88_51_1.down
theorem row_88_51 : Rows 88 51 52 := single (bind run_88_51_0 run_88_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_58_0 : PLift (cut 88 58 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_58_0 : cut 88 58 0 20 = true := vizMemCalc_run_88_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_58_1 : PLift (cut 88 58 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_58_1 : cut 88 58 20 10 = true := vizMemCalc_run_88_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_58_2 : PLift (rest 88 58 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_58_2 : rest 88 58 30 = true := vizMemCalc_run_88_58_2.down
theorem row_88_58 : Rows 88 58 59 := single (bind run_88_58_0 (bind run_88_58_1 run_88_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_19_0 : PLift (rest 89 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_19_0 : rest 89 19 0 = true := vizMemCalc_run_89_19_0.down
theorem row_89_19 : Rows 89 19 20 := single run_89_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_32_0 : PLift (cut 90 32 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_32_0 : cut 90 32 0 23 = true := vizMemCalc_run_90_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_32_1 : PLift (cut 90 32 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_32_1 : cut 90 32 23 11 = true := vizMemCalc_run_90_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_32_2 : PLift (cut 90 32 34 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_32_2 : cut 90 32 34 8 = true := vizMemCalc_run_90_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_32_3 : PLift (cut 90 32 42 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_32_3 : cut 90 32 42 2 = true := vizMemCalc_run_90_32_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_32_4 : PLift (rest 90 32 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_32_4 : rest 90 32 44 = true := vizMemCalc_run_90_32_4.down
theorem row_90_32 : Rows 90 32 33 := single (bind run_90_32_0 (bind run_90_32_1 (bind run_90_32_2 (bind run_90_32_3 run_90_32_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_66 : PLift (many 90 66 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_90_66 : many 90 66 2 = true := vizMemCalc_run_90_66.down
theorem row_90_66 : Rows 90 66 68 := block run_90_66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_128_0 : PLift (cut 90 128 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_128_0 : cut 90 128 0 11 = true := vizMemCalc_run_90_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_128_1 : PLift (rest 90 128 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_128_1 : rest 90 128 11 = true := vizMemCalc_run_90_128_1.down
theorem row_90_128 : Rows 90 128 129 := single (bind run_90_128_0 run_90_128_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_15_0 : PLift (rest 93 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_15_0 : rest 93 15 0 = true := vizMemCalc_run_93_15_0.down
theorem row_93_15 : Rows 93 15 16 := single run_93_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_75_0 : PLift (rest 97 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_75_0 : rest 97 75 0 = true := vizMemCalc_run_97_75_0.down
theorem row_97_75 : Rows 97 75 76 := single run_97_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_55_0 : PLift (cut 101 55 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_55_0 : cut 101 55 0 9 = true := vizMemCalc_run_101_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_55_1 : PLift (cut 101 55 9 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_55_1 : cut 101 55 9 11 = true := vizMemCalc_run_101_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_55_2 : PLift (rest 101 55 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_55_2 : rest 101 55 20 = true := vizMemCalc_run_101_55_2.down
theorem row_101_55 : Rows 101 55 56 := single (bind run_101_55_0 (bind run_101_55_1 run_101_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_62_0 : PLift (cut 102 62 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_62_0 : cut 102 62 0 12 = true := vizMemCalc_run_102_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_62_1 : PLift (cut 102 62 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_62_1 : cut 102 62 12 3 = true := vizMemCalc_run_102_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_62_2 : PLift (cut 102 62 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_62_2 : cut 102 62 15 14 = true := vizMemCalc_run_102_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_62_3 : PLift (cut 102 62 29 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_62_3 : cut 102 62 29 12 = true := vizMemCalc_run_102_62_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_62_4 : PLift (rest 102 62 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_62_4 : rest 102 62 41 = true := vizMemCalc_run_102_62_4.down
theorem row_102_62 : Rows 102 62 63 := single (bind run_102_62_0 (bind run_102_62_1 (bind run_102_62_2 (bind run_102_62_3 run_102_62_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_91_0 : PLift (cut 102 91 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_91_0 : cut 102 91 0 19 = true := vizMemCalc_run_102_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_91_1 : PLift (rest 102 91 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_91_1 : rest 102 91 19 = true := vizMemCalc_run_102_91_1.down
theorem row_102_91 : Rows 102 91 92 := single (bind run_102_91_0 run_102_91_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_42_0 : PLift (cut 103 42 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_42_0 : cut 103 42 0 14 = true := vizMemCalc_run_103_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_42_1 : PLift (cut 103 42 14 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_42_1 : cut 103 42 14 2 = true := vizMemCalc_run_103_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_42_2 : PLift (cut 103 42 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_42_2 : cut 103 42 16 1 = true := vizMemCalc_run_103_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_42_3 : PLift (cut 103 42 17 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_42_3 : cut 103 42 17 8 = true := vizMemCalc_run_103_42_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_42_4 : PLift (cut 103 42 25 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_42_4 : cut 103 42 25 2 = true := vizMemCalc_run_103_42_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_42_5 : PLift (rest 103 42 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_42_5 : rest 103 42 27 = true := vizMemCalc_run_103_42_5.down
theorem row_103_42 : Rows 103 42 43 := single (bind run_103_42_0 (bind run_103_42_1 (bind run_103_42_2 (bind run_103_42_3 (bind run_103_42_4 run_103_42_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_67_0 : PLift (cut 105 67 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_67_0 : cut 105 67 0 12 = true := vizMemCalc_run_105_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_67_1 : PLift (rest 105 67 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_67_1 : rest 105 67 12 = true := vizMemCalc_run_105_67_1.down
theorem row_105_67 : Rows 105 67 68 := single (bind run_105_67_0 run_105_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_112_0 : PLift (rest 105 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_112_0 : rest 105 112 0 = true := vizMemCalc_run_105_112_0.down
theorem row_105_112 : Rows 105 112 113 := single run_105_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_46 : PLift (many 107 46 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_46 : many 107 46 3 = true := vizMemCalc_run_107_46.down
theorem row_107_46 : Rows 107 46 49 := block run_107_46

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_22_0 : PLift (cut 109 22 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_22_0 : cut 109 22 0 4 = true := vizMemCalc_run_109_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_22_1 : PLift (rest 109 22 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_22_1 : rest 109 22 4 = true := vizMemCalc_run_109_22_1.down
theorem row_109_22 : Rows 109 22 23 := single (bind run_109_22_0 run_109_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_116_0 : PLift (many 116 0 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_116_0 : many 116 0 6 = true := vizMemCalc_run_116_0.down
theorem row_116_0 : Rows 116 0 6 := block run_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_39_0 : PLift (cut 118 39 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_39_0 : cut 118 39 0 14 = true := vizMemCalc_run_118_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_39_1 : PLift (cut 118 39 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_39_1 : cut 118 39 14 7 = true := vizMemCalc_run_118_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_39_2 : PLift (cut 118 39 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_39_2 : cut 118 39 21 8 = true := vizMemCalc_run_118_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_39_3 : PLift (cut 118 39 29 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_39_3 : cut 118 39 29 3 = true := vizMemCalc_run_118_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_39_4 : PLift (rest 118 39 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_39_4 : rest 118 39 32 = true := vizMemCalc_run_118_39_4.down
theorem row_118_39 : Rows 118 39 40 := single (bind run_118_39_0 (bind run_118_39_1 (bind run_118_39_2 (bind run_118_39_3 run_118_39_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_20_0 : PLift (cut 122 20 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_20_0 : cut 122 20 0 6 = true := vizMemCalc_run_122_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_20_1 : PLift (rest 122 20 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_20_1 : rest 122 20 6 = true := vizMemCalc_run_122_20_1.down
theorem row_122_20 : Rows 122 20 21 := single (bind run_122_20_0 run_122_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_23_0 : PLift (rest 124 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_23_0 : rest 124 23 0 = true := vizMemCalc_run_124_23_0.down
theorem row_124_23 : Rows 124 23 24 := single run_124_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_43_0 : PLift (rest 124 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_43_0 : rest 124 43 0 = true := vizMemCalc_run_124_43_0.down
theorem row_124_43 : Rows 124 43 44 := single run_124_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_18_0 : PLift (cut 125 18 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_18_0 : cut 125 18 0 11 = true := vizMemCalc_run_125_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_18_1 : PLift (cut 125 18 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_18_1 : cut 125 18 11 11 = true := vizMemCalc_run_125_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_18_2 : PLift (rest 125 18 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_18_2 : rest 125 18 22 = true := vizMemCalc_run_125_18_2.down
theorem row_125_18 : Rows 125 18 19 := single (bind run_125_18_0 (bind run_125_18_1 run_125_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_38_0 : PLift (cut 125 38 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_38_0 : cut 125 38 0 9 = true := vizMemCalc_run_125_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_38_1 : PLift (cut 125 38 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_38_1 : cut 125 38 9 6 = true := vizMemCalc_run_125_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_38_2 : PLift (cut 125 38 15 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_38_2 : cut 125 38 15 8 = true := vizMemCalc_run_125_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_38_3 : PLift (cut 125 38 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_38_3 : cut 125 38 23 3 = true := vizMemCalc_run_125_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_38_4 : PLift (cut 125 38 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_38_4 : cut 125 38 26 4 = true := vizMemCalc_run_125_38_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_38_5 : PLift (rest 125 38 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_38_5 : rest 125 38 30 = true := vizMemCalc_run_125_38_5.down
theorem row_125_38 : Rows 125 38 39 := single (bind run_125_38_0 (bind run_125_38_1 (bind run_125_38_2 (bind run_125_38_3 (bind run_125_38_4 run_125_38_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_71_0 : PLift (cut 125 71 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_71_0 : cut 125 71 0 5 = true := vizMemCalc_run_125_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_71_1 : PLift (cut 125 71 5 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_71_1 : cut 125 71 5 9 = true := vizMemCalc_run_125_71_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_71_2 : PLift (rest 125 71 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_71_2 : rest 125 71 14 = true := vizMemCalc_run_125_71_2.down
theorem row_125_71 : Rows 125 71 72 := single (bind run_125_71_0 (bind run_125_71_1 run_125_71_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_84_0 : PLift (cut 125 84 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_84_0 : cut 125 84 0 13 = true := vizMemCalc_run_125_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_84_1 : PLift (rest 125 84 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_84_1 : rest 125 84 13 = true := vizMemCalc_run_125_84_1.down
theorem row_125_84 : Rows 125 84 85 := single (bind run_125_84_0 run_125_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_50_0 : PLift (rest 126 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_50_0 : rest 126 50 0 = true := vizMemCalc_run_126_50_0.down
theorem row_126_50 : Rows 126 50 51 := single run_126_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_56_0 : PLift (cut 126 56 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_56_0 : cut 126 56 0 5 = true := vizMemCalc_run_126_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_56_1 : PLift (rest 126 56 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_56_1 : rest 126 56 5 = true := vizMemCalc_run_126_56_1.down
theorem row_126_56 : Rows 126 56 57 := single (bind run_126_56_0 run_126_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_94 : PLift (many 127 94 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_94 : many 127 94 2 = true := vizMemCalc_run_127_94.down
theorem row_127_94 : Rows 127 94 96 := block run_127_94

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_34_0 : PLift (rest 128 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_34_0 : rest 128 34 0 = true := vizMemCalc_run_128_34_0.down
theorem row_128_34 : Rows 128 34 35 := single run_128_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_99_0 : PLift (rest 129 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_99_0 : rest 129 99 0 = true := vizMemCalc_run_129_99_0.down
theorem row_129_99 : Rows 129 99 100 := single run_129_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_21_0 : PLift (cut 130 21 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_21_0 : cut 130 21 0 8 = true := vizMemCalc_run_130_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_21_1 : PLift (rest 130 21 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_21_1 : rest 130 21 8 = true := vizMemCalc_run_130_21_1.down
theorem row_130_21 : Rows 130 21 22 := single (bind run_130_21_0 run_130_21_1)


end KTen.SupportBatch
