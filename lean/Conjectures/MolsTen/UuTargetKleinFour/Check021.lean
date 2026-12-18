import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_14_4 : PLift (many 14 4 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_14_4 : many 14 4 3 = true := vizMemCalc_run_14_4.down
theorem row_14_4 : Rows 14 4 7 := block run_14_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_21_0 : PLift (cut 25 21 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_21_0 : cut 25 21 0 9 = true := vizMemCalc_run_25_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_21_1 : PLift (rest 25 21 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_21_1 : rest 25 21 9 = true := vizMemCalc_run_25_21_1.down
theorem row_25_21 : Rows 25 21 22 := single (bind run_25_21_0 run_25_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_48 : PLift (many 25 48 22 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_48 : many 25 48 22 = true := vizMemCalc_run_25_48.down
theorem row_25_48 : Rows 25 48 70 := block run_25_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_20_0 : PLift (cut 27 20 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_20_0 : cut 27 20 0 27 = true := vizMemCalc_run_27_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_20_1 : PLift (rest 27 20 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_20_1 : rest 27 20 27 = true := vizMemCalc_run_27_20_1.down
theorem row_27_20 : Rows 27 20 21 := single (bind run_27_20_0 run_27_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_5 : PLift (many 37 5 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_5 : many 37 5 3 = true := vizMemCalc_run_37_5.down
theorem row_37_5 : Rows 37 5 8 := block run_37_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_42 : PLift (many 37 42 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_42 : many 37 42 3 = true := vizMemCalc_run_37_42.down
theorem row_37_42 : Rows 37 42 45 := block run_37_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_23_0 : PLift (rest 45 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_23_0 : rest 45 23 0 = true := vizMemCalc_run_45_23_0.down
theorem row_45_23 : Rows 45 23 24 := single run_45_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_25_0 : PLift (rest 46 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_25_0 : rest 46 25 0 = true := vizMemCalc_run_46_25_0.down
theorem row_46_25 : Rows 46 25 26 := single run_46_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_58_0 : PLift (cut 46 58 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_58_0 : cut 46 58 0 11 = true := vizMemCalc_run_46_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_58_1 : PLift (cut 46 58 11 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_58_1 : cut 46 58 11 20 = true := vizMemCalc_run_46_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_58_2 : PLift (rest 46 58 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_58_2 : rest 46 58 31 = true := vizMemCalc_run_46_58_2.down
theorem row_46_58 : Rows 46 58 59 := single (bind run_46_58_0 (bind run_46_58_1 run_46_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_92 : PLift (many 46 92 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_92 : many 46 92 5 = true := vizMemCalc_run_46_92.down
theorem row_46_92 : Rows 46 92 97 := block run_46_92

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_35_0 : PLift (cut 48 35 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_35_0 : cut 48 35 0 5 = true := vizMemCalc_run_48_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_35_1 : PLift (cut 48 35 5 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_35_1 : cut 48 35 5 7 = true := vizMemCalc_run_48_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_35_2 : PLift (cut 48 35 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_35_2 : cut 48 35 12 4 = true := vizMemCalc_run_48_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_35_3 : PLift (cut 48 35 16 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_35_3 : cut 48 35 16 8 = true := vizMemCalc_run_48_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_35_4 : PLift (cut 48 35 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_35_4 : cut 48 35 24 4 = true := vizMemCalc_run_48_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_35_5 : PLift (cut 48 35 28 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_35_5 : cut 48 35 28 9 = true := vizMemCalc_run_48_35_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_35_6 : PLift (rest 48 35 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_35_6 : rest 48 35 37 = true := vizMemCalc_run_48_35_6.down
theorem row_48_35 : Rows 48 35 36 := single (bind run_48_35_0 (bind run_48_35_1 (bind run_48_35_2 (bind run_48_35_3 (bind run_48_35_4 (bind run_48_35_5 run_48_35_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_80_0 : PLift (cut 48 80 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_80_0 : cut 48 80 0 10 = true := vizMemCalc_run_48_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_80_1 : PLift (cut 48 80 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_80_1 : cut 48 80 10 10 = true := vizMemCalc_run_48_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_80_2 : PLift (rest 48 80 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_80_2 : rest 48 80 20 = true := vizMemCalc_run_48_80_2.down
theorem row_48_80 : Rows 48 80 81 := single (bind run_48_80_0 (bind run_48_80_1 run_48_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_109_0 : PLift (rest 48 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_109_0 : rest 48 109 0 = true := vizMemCalc_run_48_109_0.down
theorem row_48_109 : Rows 48 109 110 := single run_48_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_119_0 : PLift (cut 48 119 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_119_0 : cut 48 119 0 5 = true := vizMemCalc_run_48_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_119_1 : PLift (rest 48 119 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_119_1 : rest 48 119 5 = true := vizMemCalc_run_48_119_1.down
theorem row_48_119 : Rows 48 119 120 := single (bind run_48_119_0 run_48_119_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_33_0 : PLift (cut 49 33 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_33_0 : cut 49 33 0 29 = true := vizMemCalc_run_49_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_33_1 : PLift (rest 49 33 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_33_1 : rest 49 33 29 = true := vizMemCalc_run_49_33_1.down
theorem row_49_33 : Rows 49 33 34 := single (bind run_49_33_0 run_49_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_8_0 : PLift (cut 50 8 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_8_0 : cut 50 8 0 30 = true := vizMemCalc_run_50_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_8_1 : PLift (rest 50 8 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_8_1 : rest 50 8 30 = true := vizMemCalc_run_50_8_1.down
theorem row_50_8 : Rows 50 8 9 := single (bind run_50_8_0 run_50_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_18_0 : PLift (cut 50 18 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_18_0 : cut 50 18 0 17 = true := vizMemCalc_run_50_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_18_1 : PLift (rest 50 18 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_18_1 : rest 50 18 17 = true := vizMemCalc_run_50_18_1.down
theorem row_50_18 : Rows 50 18 19 := single (bind run_50_18_0 run_50_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_62_0 : PLift (cut 50 62 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_62_0 : cut 50 62 0 29 = true := vizMemCalc_run_50_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_62_1 : PLift (cut 50 62 29 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_62_1 : cut 50 62 29 9 = true := vizMemCalc_run_50_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_62_2 : PLift (rest 50 62 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_62_2 : rest 50 62 38 = true := vizMemCalc_run_50_62_2.down
theorem row_50_62 : Rows 50 62 63 := single (bind run_50_62_0 (bind run_50_62_1 run_50_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_88_0 : PLift (cut 50 88 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_88_0 : cut 50 88 0 4 = true := vizMemCalc_run_50_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_88_1 : PLift (cut 50 88 4 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_88_1 : cut 50 88 4 11 = true := vizMemCalc_run_50_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_88_2 : PLift (rest 50 88 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_88_2 : rest 50 88 15 = true := vizMemCalc_run_50_88_2.down
theorem row_50_88 : Rows 50 88 89 := single (bind run_50_88_0 (bind run_50_88_1 run_50_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_18_0 : PLift (cut 51 18 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_18_0 : cut 51 18 0 10 = true := vizMemCalc_run_51_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_18_1 : PLift (rest 51 18 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_18_1 : rest 51 18 10 = true := vizMemCalc_run_51_18_1.down
theorem row_51_18 : Rows 51 18 19 := single (bind run_51_18_0 run_51_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_21_0 : PLift (cut 54 21 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_21_0 : cut 54 21 0 8 = true := vizMemCalc_run_54_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_21_1 : PLift (cut 54 21 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_21_1 : cut 54 21 8 2 = true := vizMemCalc_run_54_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_21_2 : PLift (rest 54 21 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_21_2 : rest 54 21 10 = true := vizMemCalc_run_54_21_2.down
theorem row_54_21 : Rows 54 21 22 := single (bind run_54_21_0 (bind run_54_21_1 run_54_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_49_0 : PLift (cut 54 49 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_49_0 : cut 54 49 0 14 = true := vizMemCalc_run_54_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_49_1 : PLift (cut 54 49 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_49_1 : cut 54 49 14 11 = true := vizMemCalc_run_54_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_49_2 : PLift (rest 54 49 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_49_2 : rest 54 49 25 = true := vizMemCalc_run_54_49_2.down
theorem row_54_49 : Rows 54 49 50 := single (bind run_54_49_0 (bind run_54_49_1 run_54_49_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_23_0 : PLift (rest 55 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_23_0 : rest 55 23 0 = true := vizMemCalc_run_55_23_0.down
theorem row_55_23 : Rows 55 23 24 := single run_55_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_39 : PLift (many 60 39 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_39 : many 60 39 2 = true := vizMemCalc_run_60_39.down
theorem row_60_39 : Rows 60 39 41 := block run_60_39

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_1_0 : PLift (cut 62 1 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_62_1_0 : cut 62 1 0 3 = true := vizMemCalc_run_62_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_1_1 : PLift (rest 62 1 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_1_1 : rest 62 1 3 = true := vizMemCalc_run_62_1_1.down
theorem row_62_1 : Rows 62 1 2 := single (bind run_62_1_0 run_62_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_9 : PLift (many 69 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_9 : many 69 9 2 = true := vizMemCalc_run_69_9.down
theorem row_69_9 : Rows 69 9 11 := block run_69_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_16_0 : PLift (cut 69 16 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_16_0 : cut 69 16 0 9 = true := vizMemCalc_run_69_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_16_1 : PLift (rest 69 16 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_16_1 : rest 69 16 9 = true := vizMemCalc_run_69_16_1.down
theorem row_69_16 : Rows 69 16 17 := single (bind run_69_16_0 run_69_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_68 : PLift (many 69 68 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_68 : many 69 68 5 = true := vizMemCalc_run_69_68.down
theorem row_69_68 : Rows 69 68 73 := block run_69_68

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_51_0 : PLift (cut 70 51 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_51_0 : cut 70 51 0 29 = true := vizMemCalc_run_70_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_51_1 : PLift (rest 70 51 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_51_1 : rest 70 51 29 = true := vizMemCalc_run_70_51_1.down
theorem row_70_51 : Rows 70 51 52 := single (bind run_70_51_0 run_70_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_64_0 : PLift (rest 70 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_64_0 : rest 70 64 0 = true := vizMemCalc_run_70_64_0.down
theorem row_70_64 : Rows 70 64 65 := single run_70_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_56_0 : PLift (cut 71 56 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_56_0 : cut 71 56 0 19 = true := vizMemCalc_run_71_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_56_1 : PLift (cut 71 56 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_56_1 : cut 71 56 19 9 = true := vizMemCalc_run_71_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_56_2 : PLift (cut 71 56 28 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_56_2 : cut 71 56 28 7 = true := vizMemCalc_run_71_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_56_3 : PLift (rest 71 56 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_56_3 : rest 71 56 35 = true := vizMemCalc_run_71_56_3.down
theorem row_71_56 : Rows 71 56 57 := single (bind run_71_56_0 (bind run_71_56_1 (bind run_71_56_2 run_71_56_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_104_0 : PLift (rest 71 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_104_0 : rest 71 104 0 = true := vizMemCalc_run_71_104_0.down
theorem row_71_104 : Rows 71 104 105 := single run_71_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_31_0 : PLift (cut 72 31 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_31_0 : cut 72 31 0 35 = true := vizMemCalc_run_72_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_31_1 : PLift (rest 72 31 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_31_1 : rest 72 31 35 = true := vizMemCalc_run_72_31_1.down
theorem row_72_31 : Rows 72 31 32 := single (bind run_72_31_0 run_72_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_86_0 : PLift (cut 73 86 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_86_0 : cut 73 86 0 6 = true := vizMemCalc_run_73_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_86_1 : PLift (cut 73 86 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_86_1 : cut 73 86 6 7 = true := vizMemCalc_run_73_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_86_2 : PLift (cut 73 86 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_86_2 : cut 73 86 13 7 = true := vizMemCalc_run_73_86_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_86_3 : PLift (cut 73 86 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_86_3 : cut 73 86 20 6 = true := vizMemCalc_run_73_86_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_86_4 : PLift (rest 73 86 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_86_4 : rest 73 86 26 = true := vizMemCalc_run_73_86_4.down
theorem row_73_86 : Rows 73 86 87 := single (bind run_73_86_0 (bind run_73_86_1 (bind run_73_86_2 (bind run_73_86_3 run_73_86_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_6_0 : PLift (rest 74 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_6_0 : rest 74 6 0 = true := vizMemCalc_run_74_6_0.down
theorem row_74_6 : Rows 74 6 7 := single run_74_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_80_0 : PLift (cut 74 80 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_80_0 : cut 74 80 0 14 = true := vizMemCalc_run_74_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_80_1 : PLift (cut 74 80 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_80_1 : cut 74 80 14 8 = true := vizMemCalc_run_74_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_80_2 : PLift (cut 74 80 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_80_2 : cut 74 80 22 6 = true := vizMemCalc_run_74_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_80_3 : PLift (rest 74 80 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_80_3 : rest 74 80 28 = true := vizMemCalc_run_74_80_3.down
theorem row_74_80 : Rows 74 80 81 := single (bind run_74_80_0 (bind run_74_80_1 (bind run_74_80_2 run_74_80_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_11_0 : PLift (rest 75 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_11_0 : rest 75 11 0 = true := vizMemCalc_run_75_11_0.down
theorem row_75_11 : Rows 75 11 12 := single run_75_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_28_0 : PLift (cut 75 28 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_28_0 : cut 75 28 0 11 = true := vizMemCalc_run_75_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_28_1 : PLift (cut 75 28 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_28_1 : cut 75 28 11 6 = true := vizMemCalc_run_75_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_28_2 : PLift (cut 75 28 17 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_28_2 : cut 75 28 17 14 = true := vizMemCalc_run_75_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_28_3 : PLift (rest 75 28 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_28_3 : rest 75 28 31 = true := vizMemCalc_run_75_28_3.down
theorem row_75_28 : Rows 75 28 29 := single (bind run_75_28_0 (bind run_75_28_1 (bind run_75_28_2 run_75_28_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_6_0 : PLift (cut 76 6 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_6_0 : cut 76 6 0 13 = true := vizMemCalc_run_76_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_6_1 : PLift (cut 76 6 13 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_6_1 : cut 76 6 13 25 = true := vizMemCalc_run_76_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_6_2 : PLift (rest 76 6 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_6_2 : rest 76 6 38 = true := vizMemCalc_run_76_6_2.down
theorem row_76_6 : Rows 76 6 7 := single (bind run_76_6_0 (bind run_76_6_1 run_76_6_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_12_0 : PLift (rest 77 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_12_0 : rest 77 12 0 = true := vizMemCalc_run_77_12_0.down
theorem row_77_12 : Rows 77 12 13 := single run_77_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_16_0 : PLift (rest 77 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_16_0 : rest 77 16 0 = true := vizMemCalc_run_77_16_0.down
theorem row_77_16 : Rows 77 16 17 := single run_77_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_26_0 : PLift (cut 78 26 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_26_0 : cut 78 26 0 3 = true := vizMemCalc_run_78_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_26_1 : PLift (rest 78 26 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_26_1 : rest 78 26 3 = true := vizMemCalc_run_78_26_1.down
theorem row_78_26 : Rows 78 26 27 := single (bind run_78_26_0 run_78_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_11_0 : PLift (rest 81 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_11_0 : rest 81 11 0 = true := vizMemCalc_run_81_11_0.down
theorem row_81_11 : Rows 81 11 12 := single run_81_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_107_0 : PLift (cut 82 107 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_107_0 : cut 82 107 0 7 = true := vizMemCalc_run_82_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_107_1 : PLift (rest 82 107 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_107_1 : rest 82 107 7 = true := vizMemCalc_run_82_107_1.down
theorem row_82_107 : Rows 82 107 108 := single (bind run_82_107_0 run_82_107_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_67 : PLift (many 84 67 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_67 : many 84 67 2 = true := vizMemCalc_run_84_67.down
theorem row_84_67 : Rows 84 67 69 := block run_84_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_72_0 : PLift (cut 84 72 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_72_0 : cut 84 72 0 16 = true := vizMemCalc_run_84_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_72_1 : PLift (rest 84 72 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_72_1 : rest 84 72 16 = true := vizMemCalc_run_84_72_1.down
theorem row_84_72 : Rows 84 72 73 := single (bind run_84_72_0 run_84_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_79_0 : PLift (cut 84 79 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_79_0 : cut 84 79 0 24 = true := vizMemCalc_run_84_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_79_1 : PLift (rest 84 79 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_79_1 : rest 84 79 24 = true := vizMemCalc_run_84_79_1.down
theorem row_84_79 : Rows 84 79 80 := single (bind run_84_79_0 run_84_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_101_0 : PLift (rest 84 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_101_0 : rest 84 101 0 = true := vizMemCalc_run_84_101_0.down
theorem row_84_101 : Rows 84 101 102 := single run_84_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_49_0 : PLift (cut 87 49 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_49_0 : cut 87 49 0 31 = true := vizMemCalc_run_87_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_49_1 : PLift (rest 87 49 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_49_1 : rest 87 49 31 = true := vizMemCalc_run_87_49_1.down
theorem row_87_49 : Rows 87 49 50 := single (bind run_87_49_0 run_87_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_49_0 : PLift (cut 88 49 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_49_0 : cut 88 49 0 27 = true := vizMemCalc_run_88_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_49_1 : PLift (cut 88 49 27 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_49_1 : cut 88 49 27 15 = true := vizMemCalc_run_88_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_49_2 : PLift (rest 88 49 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_49_2 : rest 88 49 42 = true := vizMemCalc_run_88_49_2.down
theorem row_88_49 : Rows 88 49 50 := single (bind run_88_49_0 (bind run_88_49_1 run_88_49_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_99_0 : PLift (rest 88 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_99_0 : rest 88 99 0 = true := vizMemCalc_run_88_99_0.down
theorem row_88_99 : Rows 88 99 100 := single run_88_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_47_0 : PLift (cut 89 47 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_47_0 : cut 89 47 0 11 = true := vizMemCalc_run_89_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_47_1 : PLift (cut 89 47 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_47_1 : cut 89 47 11 7 = true := vizMemCalc_run_89_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_47_2 : PLift (cut 89 47 18 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_47_2 : cut 89 47 18 1 = true := vizMemCalc_run_89_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_47_3 : PLift (cut 89 47 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_47_3 : cut 89 47 19 6 = true := vizMemCalc_run_89_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_47_4 : PLift (cut 89 47 25 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_47_4 : cut 89 47 25 10 = true := vizMemCalc_run_89_47_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_47_5 : PLift (rest 89 47 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_47_5 : rest 89 47 35 = true := vizMemCalc_run_89_47_5.down
theorem row_89_47 : Rows 89 47 48 := single (bind run_89_47_0 (bind run_89_47_1 (bind run_89_47_2 (bind run_89_47_3 (bind run_89_47_4 run_89_47_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_0 : PLift (cut 89 51 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_51_0 : cut 89 51 0 9 = true := vizMemCalc_run_89_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_1 : PLift (cut 89 51 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_51_1 : cut 89 51 9 5 = true := vizMemCalc_run_89_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_2 : PLift (cut 89 51 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_51_2 : cut 89 51 14 8 = true := vizMemCalc_run_89_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_3 : PLift (cut 89 51 22 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_51_3 : cut 89 51 22 2 = true := vizMemCalc_run_89_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_4 : PLift (cut 89 51 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_51_4 : cut 89 51 24 4 = true := vizMemCalc_run_89_51_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_5 : PLift (cut 89 51 28 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_51_5 : cut 89 51 28 1 = true := vizMemCalc_run_89_51_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_6 : PLift (cut 89 51 29 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_51_6 : cut 89 51 29 1 = true := vizMemCalc_run_89_51_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_51_7 : PLift (rest 89 51 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_51_7 : rest 89 51 30 = true := vizMemCalc_run_89_51_7.down
theorem row_89_51 : Rows 89 51 52 := single (bind run_89_51_0 (bind run_89_51_1 (bind run_89_51_2 (bind run_89_51_3 (bind run_89_51_4 (bind run_89_51_5 (bind run_89_51_6 run_89_51_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_56_0 : PLift (cut 89 56 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_56_0 : cut 89 56 0 18 = true := vizMemCalc_run_89_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_56_1 : PLift (cut 89 56 18 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_56_1 : cut 89 56 18 9 = true := vizMemCalc_run_89_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_56_2 : PLift (cut 89 56 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_56_2 : cut 89 56 27 7 = true := vizMemCalc_run_89_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_56_3 : PLift (cut 89 56 34 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_56_3 : cut 89 56 34 4 = true := vizMemCalc_run_89_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_56_4 : PLift (rest 89 56 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_56_4 : rest 89 56 38 = true := vizMemCalc_run_89_56_4.down
theorem row_89_56 : Rows 89 56 57 := single (bind run_89_56_0 (bind run_89_56_1 (bind run_89_56_2 (bind run_89_56_3 run_89_56_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_10_0 : PLift (cut 90 10 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_10_0 : cut 90 10 0 24 = true := vizMemCalc_run_90_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_10_1 : PLift (cut 90 10 24 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_10_1 : cut 90 10 24 8 = true := vizMemCalc_run_90_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_10_2 : PLift (rest 90 10 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_10_2 : rest 90 10 32 = true := vizMemCalc_run_90_10_2.down
theorem row_90_10 : Rows 90 10 11 := single (bind run_90_10_0 (bind run_90_10_1 run_90_10_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_50_0 : PLift (cut 90 50 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_50_0 : cut 90 50 0 26 = true := vizMemCalc_run_90_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_50_1 : PLift (cut 90 50 26 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_50_1 : cut 90 50 26 12 = true := vizMemCalc_run_90_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_50_2 : PLift (rest 90 50 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_50_2 : rest 90 50 38 = true := vizMemCalc_run_90_50_2.down
theorem row_90_50 : Rows 90 50 51 := single (bind run_90_50_0 (bind run_90_50_1 run_90_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_120 : PLift (many 90 120 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_90_120 : many 90 120 2 = true := vizMemCalc_run_90_120.down
theorem row_90_120 : Rows 90 120 122 := block run_90_120

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_126_0 : PLift (cut 90 126 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_126_0 : cut 90 126 0 10 = true := vizMemCalc_run_90_126_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_126_1 : PLift (rest 90 126 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_126_1 : rest 90 126 10 = true := vizMemCalc_run_90_126_1.down
theorem row_90_126 : Rows 90 126 127 := single (bind run_90_126_0 run_90_126_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_66 : PLift (many 97 66 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_66 : many 97 66 3 = true := vizMemCalc_run_97_66.down
theorem row_97_66 : Rows 97 66 69 := block run_97_66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_78_0 : PLift (cut 97 78 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_78_0 : cut 97 78 0 9 = true := vizMemCalc_run_97_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_78_1 : PLift (rest 97 78 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_78_1 : rest 97 78 9 = true := vizMemCalc_run_97_78_1.down
theorem row_97_78 : Rows 97 78 79 := single (bind run_97_78_0 run_97_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_27_0 : PLift (cut 98 27 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_27_0 : cut 98 27 0 8 = true := vizMemCalc_run_98_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_27_1 : PLift (cut 98 27 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_27_1 : cut 98 27 8 9 = true := vizMemCalc_run_98_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_27_2 : PLift (cut 98 27 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_27_2 : cut 98 27 17 5 = true := vizMemCalc_run_98_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_27_3 : PLift (cut 98 27 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_27_3 : cut 98 27 22 6 = true := vizMemCalc_run_98_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_27_4 : PLift (rest 98 27 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_27_4 : rest 98 27 28 = true := vizMemCalc_run_98_27_4.down
theorem row_98_27 : Rows 98 27 28 := single (bind run_98_27_0 (bind run_98_27_1 (bind run_98_27_2 (bind run_98_27_3 run_98_27_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_42_0 : PLift (cut 98 42 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_42_0 : cut 98 42 0 15 = true := vizMemCalc_run_98_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_42_1 : PLift (cut 98 42 15 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_42_1 : cut 98 42 15 11 = true := vizMemCalc_run_98_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_42_2 : PLift (cut 98 42 26 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_42_2 : cut 98 42 26 15 = true := vizMemCalc_run_98_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_42_3 : PLift (rest 98 42 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_42_3 : rest 98 42 41 = true := vizMemCalc_run_98_42_3.down
theorem row_98_42 : Rows 98 42 43 := single (bind run_98_42_0 (bind run_98_42_1 (bind run_98_42_2 run_98_42_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_99_0 : PLift (many 99 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_99_0 : many 99 0 4 = true := vizMemCalc_run_99_0.down
theorem row_99_0 : Rows 99 0 4 := block run_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_27_0 : PLift (cut 101 27 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_27_0 : cut 101 27 0 22 = true := vizMemCalc_run_101_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_27_1 : PLift (rest 101 27 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_27_1 : rest 101 27 22 = true := vizMemCalc_run_101_27_1.down
theorem row_101_27 : Rows 101 27 28 := single (bind run_101_27_0 run_101_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_68 : PLift (many 101 68 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_68 : many 101 68 2 = true := vizMemCalc_run_101_68.down
theorem row_101_68 : Rows 101 68 70 := block run_101_68

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_33_0 : PLift (cut 103 33 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_33_0 : cut 103 33 0 15 = true := vizMemCalc_run_103_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_33_1 : PLift (cut 103 33 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_33_1 : cut 103 33 15 6 = true := vizMemCalc_run_103_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_33_2 : PLift (cut 103 33 21 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_33_2 : cut 103 33 21 2 = true := vizMemCalc_run_103_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_33_3 : PLift (rest 103 33 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_33_3 : rest 103 33 23 = true := vizMemCalc_run_103_33_3.down
theorem row_103_33 : Rows 103 33 34 := single (bind run_103_33_0 (bind run_103_33_1 (bind run_103_33_2 run_103_33_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_16_0 : PLift (rest 109 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_16_0 : rest 109 16 0 = true := vizMemCalc_run_109_16_0.down
theorem row_109_16 : Rows 109 16 17 := single run_109_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_83_0 : PLift (cut 119 83 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_83_0 : cut 119 83 0 19 = true := vizMemCalc_run_119_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_83_1 : PLift (rest 119 83 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_83_1 : rest 119 83 19 = true := vizMemCalc_run_119_83_1.down
theorem row_119_83 : Rows 119 83 84 := single (bind run_119_83_0 run_119_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_108_0 : PLift (cut 119 108 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_108_0 : cut 119 108 0 7 = true := vizMemCalc_run_119_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_108_1 : PLift (cut 119 108 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_108_1 : cut 119 108 7 1 = true := vizMemCalc_run_119_108_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_108_2 : PLift (rest 119 108 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_108_2 : rest 119 108 8 = true := vizMemCalc_run_119_108_2.down
theorem row_119_108 : Rows 119 108 109 := single (bind run_119_108_0 (bind run_119_108_1 run_119_108_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_16 : PLift (many 121 16 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_16 : many 121 16 3 = true := vizMemCalc_run_121_16.down
theorem row_121_16 : Rows 121 16 19 := block run_121_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_18_0 : PLift (cut 123 18 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_18_0 : cut 123 18 0 5 = true := vizMemCalc_run_123_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_18_1 : PLift (cut 123 18 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_18_1 : cut 123 18 5 2 = true := vizMemCalc_run_123_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_18_2 : PLift (rest 123 18 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_18_2 : rest 123 18 7 = true := vizMemCalc_run_123_18_2.down
theorem row_123_18 : Rows 123 18 19 := single (bind run_123_18_0 (bind run_123_18_1 run_123_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_49_0 : PLift (rest 125 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_49_0 : rest 125 49 0 = true := vizMemCalc_run_125_49_0.down
theorem row_125_49 : Rows 125 49 50 := single run_125_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_53_0 : PLift (cut 125 53 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_53_0 : cut 125 53 0 5 = true := vizMemCalc_run_125_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_53_1 : PLift (cut 125 53 5 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_53_1 : cut 125 53 5 11 = true := vizMemCalc_run_125_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_53_2 : PLift (cut 125 53 16 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_53_2 : cut 125 53 16 18 = true := vizMemCalc_run_125_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_53_3 : PLift (rest 125 53 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_53_3 : rest 125 53 34 = true := vizMemCalc_run_125_53_3.down
theorem row_125_53 : Rows 125 53 54 := single (bind run_125_53_0 (bind run_125_53_1 (bind run_125_53_2 run_125_53_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_59_0 : PLift (cut 125 59 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_59_0 : cut 125 59 0 25 = true := vizMemCalc_run_125_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_59_1 : PLift (rest 125 59 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_59_1 : rest 125 59 25 = true := vizMemCalc_run_125_59_1.down
theorem row_125_59 : Rows 125 59 60 := single (bind run_125_59_0 run_125_59_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_31_0 : PLift (cut 126 31 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_31_0 : cut 126 31 0 13 = true := vizMemCalc_run_126_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_31_1 : PLift (rest 126 31 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_31_1 : rest 126 31 13 = true := vizMemCalc_run_126_31_1.down
theorem row_126_31 : Rows 126 31 32 := single (bind run_126_31_0 run_126_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_55_0 : PLift (rest 126 55 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_55_0 : rest 126 55 0 = true := vizMemCalc_run_126_55_0.down
theorem row_126_55 : Rows 126 55 56 := single run_126_55_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_52_0 : PLift (cut 129 52 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_52_0 : cut 129 52 0 22 = true := vizMemCalc_run_129_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_52_1 : PLift (cut 129 52 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_52_1 : cut 129 52 22 8 = true := vizMemCalc_run_129_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_52_2 : PLift (cut 129 52 30 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_52_2 : cut 129 52 30 24 = true := vizMemCalc_run_129_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_52_3 : PLift (rest 129 52 54 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_52_3 : rest 129 52 54 = true := vizMemCalc_run_129_52_3.down
theorem row_129_52 : Rows 129 52 53 := single (bind run_129_52_0 (bind run_129_52_1 (bind run_129_52_2 run_129_52_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_101_0 : PLift (rest 129 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_101_0 : rest 129 101 0 = true := vizMemCalc_run_129_101_0.down
theorem row_129_101 : Rows 129 101 102 := single run_129_101_0


end KTen.SupportBatch
