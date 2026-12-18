import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_5_9 : PLift (many 5 9 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_5_9 : many 5 9 3 = true := vizMemCalc_run_5_9.down
theorem row_5_9 : Rows 5 9 12 := block run_5_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_8_0 : PLift (cut 6 8 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_8_0 : cut 6 8 0 2 = true := vizMemCalc_run_6_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_8_1 : PLift (rest 6 8 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_8_1 : rest 6 8 2 = true := vizMemCalc_run_6_8_1.down
theorem row_6_8 : Rows 6 8 9 := single (bind run_6_8_0 run_6_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_12_0 : PLift (rest 20 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_12_0 : rest 20 12 0 = true := vizMemCalc_run_20_12_0.down
theorem row_20_12 : Rows 20 12 13 := single run_20_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_26 : PLift (many 21 26 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_21_26 : many 21 26 8 = true := vizMemCalc_run_21_26.down
theorem row_21_26 : Rows 21 26 34 := block run_21_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_15_0 : PLift (cut 22 15 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_22_15_0 : cut 22 15 0 18 = true := vizMemCalc_run_22_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_15_1 : PLift (rest 22 15 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_22_15_1 : rest 22 15 18 = true := vizMemCalc_run_22_15_1.down
theorem row_22_15 : Rows 22 15 16 := single (bind run_22_15_0 run_22_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_0_0 : PLift (cut 25 0 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_0_0 : cut 25 0 0 7 = true := vizMemCalc_run_25_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_0_1 : PLift (rest 25 0 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_0_1 : rest 25 0 7 = true := vizMemCalc_run_25_0_1.down
theorem row_25_0 : Rows 25 0 1 := single (bind run_25_0_0 run_25_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_10_0 : PLift (rest 25 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_10_0 : rest 25 10 0 = true := vizMemCalc_run_25_10_0.down
theorem row_25_10 : Rows 25 10 11 := single run_25_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_28 : PLift (many 28 28 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_28 : many 28 28 2 = true := vizMemCalc_run_28_28.down
theorem row_28_28 : Rows 28 28 30 := block run_28_28

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_41_0 : PLift (cut 28 41 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_41_0 : cut 28 41 0 4 = true := vizMemCalc_run_28_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_41_1 : PLift (cut 28 41 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_41_1 : cut 28 41 4 1 = true := vizMemCalc_run_28_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_41_2 : PLift (cut 28 41 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_41_2 : cut 28 41 5 6 = true := vizMemCalc_run_28_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_41_3 : PLift (cut 28 41 11 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_41_3 : cut 28 41 11 15 = true := vizMemCalc_run_28_41_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_41_4 : PLift (rest 28 41 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_41_4 : rest 28 41 26 = true := vizMemCalc_run_28_41_4.down
theorem row_28_41 : Rows 28 41 42 := single (bind run_28_41_0 (bind run_28_41_1 (bind run_28_41_2 (bind run_28_41_3 run_28_41_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_27 : PLift (many 44 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_27 : many 44 27 2 = true := vizMemCalc_run_44_27.down
theorem row_44_27 : Rows 44 27 29 := block run_44_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_80_0 : PLift (cut 45 80 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_80_0 : cut 45 80 0 8 = true := vizMemCalc_run_45_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_80_1 : PLift (cut 45 80 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_80_1 : cut 45 80 8 9 = true := vizMemCalc_run_45_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_80_2 : PLift (rest 45 80 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_80_2 : rest 45 80 17 = true := vizMemCalc_run_45_80_2.down
theorem row_45_80 : Rows 45 80 81 := single (bind run_45_80_0 (bind run_45_80_1 run_45_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_30_0 : PLift (cut 46 30 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_30_0 : cut 46 30 0 15 = true := vizMemCalc_run_46_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_30_1 : PLift (cut 46 30 15 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_30_1 : cut 46 30 15 16 = true := vizMemCalc_run_46_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_30_2 : PLift (rest 46 30 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_30_2 : rest 46 30 31 = true := vizMemCalc_run_46_30_2.down
theorem row_46_30 : Rows 46 30 31 := single (bind run_46_30_0 (bind run_46_30_1 run_46_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_82_0 : PLift (cut 47 82 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_82_0 : cut 47 82 0 8 = true := vizMemCalc_run_47_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_82_1 : PLift (cut 47 82 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_82_1 : cut 47 82 8 6 = true := vizMemCalc_run_47_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_82_2 : PLift (cut 47 82 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_82_2 : cut 47 82 14 4 = true := vizMemCalc_run_47_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_82_3 : PLift (cut 47 82 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_82_3 : cut 47 82 18 5 = true := vizMemCalc_run_47_82_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_82_4 : PLift (rest 47 82 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_82_4 : rest 47 82 23 = true := vizMemCalc_run_47_82_4.down
theorem row_47_82 : Rows 47 82 83 := single (bind run_47_82_0 (bind run_47_82_1 (bind run_47_82_2 (bind run_47_82_3 run_47_82_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_61_0 : PLift (cut 48 61 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_61_0 : cut 48 61 0 23 = true := vizMemCalc_run_48_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_61_1 : PLift (cut 48 61 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_61_1 : cut 48 61 23 15 = true := vizMemCalc_run_48_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_61_2 : PLift (rest 48 61 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_61_2 : rest 48 61 38 = true := vizMemCalc_run_48_61_2.down
theorem row_48_61 : Rows 48 61 62 := single (bind run_48_61_0 (bind run_48_61_1 run_48_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_113_0 : PLift (cut 48 113 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_113_0 : cut 48 113 0 5 = true := vizMemCalc_run_48_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_113_1 : PLift (cut 48 113 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_113_1 : cut 48 113 5 2 = true := vizMemCalc_run_48_113_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_113_2 : PLift (rest 48 113 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_113_2 : rest 48 113 7 = true := vizMemCalc_run_48_113_2.down
theorem row_48_113 : Rows 48 113 114 := single (bind run_48_113_0 (bind run_48_113_1 run_48_113_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_10 : PLift (many 49 10 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_49_10 : many 49 10 4 = true := vizMemCalc_run_49_10.down
theorem row_49_10 : Rows 49 10 14 := block run_49_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_57_0 : PLift (cut 49 57 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_57_0 : cut 49 57 0 24 = true := vizMemCalc_run_49_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_57_1 : PLift (rest 49 57 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_57_1 : rest 49 57 24 = true := vizMemCalc_run_49_57_1.down
theorem row_49_57 : Rows 49 57 58 := single (bind run_49_57_0 run_49_57_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_58_0 : PLift (rest 49 58 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_58_0 : rest 49 58 0 = true := vizMemCalc_run_49_58_0.down
theorem row_49_58 : Rows 49 58 59 := single run_49_58_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_87_0 : PLift (cut 50 87 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_87_0 : cut 50 87 0 8 = true := vizMemCalc_run_50_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_87_1 : PLift (cut 50 87 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_87_1 : cut 50 87 8 5 = true := vizMemCalc_run_50_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_87_2 : PLift (cut 50 87 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_87_2 : cut 50 87 13 9 = true := vizMemCalc_run_50_87_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_87_3 : PLift (rest 50 87 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_87_3 : rest 50 87 22 = true := vizMemCalc_run_50_87_3.down
theorem row_50_87 : Rows 50 87 88 := single (bind run_50_87_0 (bind run_50_87_1 (bind run_50_87_2 run_50_87_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_83_0 : PLift (cut 51 83 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_83_0 : cut 51 83 0 16 = true := vizMemCalc_run_51_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_83_1 : PLift (cut 51 83 16 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_83_1 : cut 51 83 16 3 = true := vizMemCalc_run_51_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_83_2 : PLift (rest 51 83 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_83_2 : rest 51 83 19 = true := vizMemCalc_run_51_83_2.down
theorem row_51_83 : Rows 51 83 84 := single (bind run_51_83_0 (bind run_51_83_1 run_51_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_125_0 : PLift (cut 52 125 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_125_0 : cut 52 125 0 13 = true := vizMemCalc_run_52_125_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_125_1 : PLift (rest 52 125 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_125_1 : rest 52 125 13 = true := vizMemCalc_run_52_125_1.down
theorem row_52_125 : Rows 52 125 126 := single (bind run_52_125_0 run_52_125_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_15 : PLift (many 55 15 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_15 : many 55 15 3 = true := vizMemCalc_run_55_15.down
theorem row_55_15 : Rows 55 15 18 := block run_55_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_0 : PLift (cut 58 40 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_40_0 : cut 58 40 0 13 = true := vizMemCalc_run_58_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_1 : PLift (cut 58 40 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_40_1 : cut 58 40 13 4 = true := vizMemCalc_run_58_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_2 : PLift (cut 58 40 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_40_2 : cut 58 40 17 3 = true := vizMemCalc_run_58_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_3 : PLift (cut 58 40 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_40_3 : cut 58 40 20 5 = true := vizMemCalc_run_58_40_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_4 : PLift (cut 58 40 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_40_4 : cut 58 40 25 4 = true := vizMemCalc_run_58_40_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_5 : PLift (cut 58 40 29 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_40_5 : cut 58 40 29 5 = true := vizMemCalc_run_58_40_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_6 : PLift (cut 58 40 34 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_40_6 : cut 58 40 34 1 = true := vizMemCalc_run_58_40_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_40_7 : PLift (rest 58 40 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_40_7 : rest 58 40 35 = true := vizMemCalc_run_58_40_7.down
theorem row_58_40 : Rows 58 40 41 := single (bind run_58_40_0 (bind run_58_40_1 (bind run_58_40_2 (bind run_58_40_3 (bind run_58_40_4 (bind run_58_40_5 (bind run_58_40_6 run_58_40_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_42_0 : PLift (cut 58 42 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_42_0 : cut 58 42 0 37 = true := vizMemCalc_run_58_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_42_1 : PLift (rest 58 42 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_42_1 : rest 58 42 37 = true := vizMemCalc_run_58_42_1.down
theorem row_58_42 : Rows 58 42 43 := single (bind run_58_42_0 run_58_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_80_0 : PLift (cut 58 80 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_80_0 : cut 58 80 0 21 = true := vizMemCalc_run_58_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_80_1 : PLift (rest 58 80 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_80_1 : rest 58 80 21 = true := vizMemCalc_run_58_80_1.down
theorem row_58_80 : Rows 58 80 81 := single (bind run_58_80_0 run_58_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_107_0 : PLift (cut 58 107 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_107_0 : cut 58 107 0 8 = true := vizMemCalc_run_58_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_107_1 : PLift (cut 58 107 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_107_1 : cut 58 107 8 3 = true := vizMemCalc_run_58_107_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_107_2 : PLift (rest 58 107 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_107_2 : rest 58 107 11 = true := vizMemCalc_run_58_107_2.down
theorem row_58_107 : Rows 58 107 108 := single (bind run_58_107_0 (bind run_58_107_1 run_58_107_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_5_0 : PLift (cut 59 5 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_5_0 : cut 59 5 0 20 = true := vizMemCalc_run_59_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_5_1 : PLift (rest 59 5 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_5_1 : rest 59 5 20 = true := vizMemCalc_run_59_5_1.down
theorem row_59_5 : Rows 59 5 6 := single (bind run_59_5_0 run_59_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_45 : PLift (many 65 45 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_45 : many 65 45 3 = true := vizMemCalc_run_65_45.down
theorem row_65_45 : Rows 65 45 48 := block run_65_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_52_0 : PLift (rest 65 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_65_52_0 : rest 65 52 0 = true := vizMemCalc_run_65_52_0.down
theorem row_65_52 : Rows 65 52 53 := single run_65_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_15 : PLift (many 67 15 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_15 : many 67 15 2 = true := vizMemCalc_run_67_15.down
theorem row_67_15 : Rows 67 15 17 := block run_67_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_41_0 : PLift (cut 70 41 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_41_0 : cut 70 41 0 14 = true := vizMemCalc_run_70_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_41_1 : PLift (cut 70 41 14 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_41_1 : cut 70 41 14 9 = true := vizMemCalc_run_70_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_41_2 : PLift (cut 70 41 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_41_2 : cut 70 41 23 4 = true := vizMemCalc_run_70_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_41_3 : PLift (cut 70 41 27 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_41_3 : cut 70 41 27 6 = true := vizMemCalc_run_70_41_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_41_4 : PLift (rest 70 41 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_41_4 : rest 70 41 33 = true := vizMemCalc_run_70_41_4.down
theorem row_70_41 : Rows 70 41 42 := single (bind run_70_41_0 (bind run_70_41_1 (bind run_70_41_2 (bind run_70_41_3 run_70_41_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_81_0 : PLift (cut 72 81 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_81_0 : cut 72 81 0 21 = true := vizMemCalc_run_72_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_81_1 : PLift (rest 72 81 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_81_1 : rest 72 81 21 = true := vizMemCalc_run_72_81_1.down
theorem row_72_81 : Rows 72 81 82 := single (bind run_72_81_0 run_72_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_32_0 : PLift (cut 73 32 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_32_0 : cut 73 32 0 19 = true := vizMemCalc_run_73_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_32_1 : PLift (cut 73 32 19 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_32_1 : cut 73 32 19 15 = true := vizMemCalc_run_73_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_32_2 : PLift (rest 73 32 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_32_2 : rest 73 32 34 = true := vizMemCalc_run_73_32_2.down
theorem row_73_32 : Rows 73 32 33 := single (bind run_73_32_0 (bind run_73_32_1 run_73_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_113_0 : PLift (rest 73 113 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_113_0 : rest 73 113 0 = true := vizMemCalc_run_73_113_0.down
theorem row_73_113 : Rows 73 113 114 := single run_73_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_2_0 : PLift (rest 74 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_2_0 : rest 74 2 0 = true := vizMemCalc_run_74_2_0.down
theorem row_74_2 : Rows 74 2 3 := single run_74_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_39_0 : PLift (cut 74 39 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_39_0 : cut 74 39 0 10 = true := vizMemCalc_run_74_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_39_1 : PLift (cut 74 39 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_39_1 : cut 74 39 10 3 = true := vizMemCalc_run_74_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_39_2 : PLift (cut 74 39 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_39_2 : cut 74 39 13 10 = true := vizMemCalc_run_74_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_39_3 : PLift (cut 74 39 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_39_3 : cut 74 39 23 6 = true := vizMemCalc_run_74_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_39_4 : PLift (cut 74 39 29 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_39_4 : cut 74 39 29 12 = true := vizMemCalc_run_74_39_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_39_5 : PLift (rest 74 39 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_39_5 : rest 74 39 41 = true := vizMemCalc_run_74_39_5.down
theorem row_74_39 : Rows 74 39 40 := single (bind run_74_39_0 (bind run_74_39_1 (bind run_74_39_2 (bind run_74_39_3 (bind run_74_39_4 run_74_39_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_97_0 : PLift (cut 74 97 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_97_0 : cut 74 97 0 10 = true := vizMemCalc_run_74_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_97_1 : PLift (cut 74 97 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_97_1 : cut 74 97 10 4 = true := vizMemCalc_run_74_97_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_97_2 : PLift (cut 74 97 14 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_97_2 : cut 74 97 14 12 = true := vizMemCalc_run_74_97_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_97_3 : PLift (rest 74 97 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_97_3 : rest 74 97 26 = true := vizMemCalc_run_74_97_3.down
theorem row_74_97 : Rows 74 97 98 := single (bind run_74_97_0 (bind run_74_97_1 (bind run_74_97_2 run_74_97_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_122_0 : PLift (rest 74 122 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_122_0 : rest 74 122 0 = true := vizMemCalc_run_74_122_0.down
theorem row_74_122 : Rows 74 122 123 := single run_74_122_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_137_0 : PLift (cut 74 137 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_137_0 : cut 74 137 0 11 = true := vizMemCalc_run_74_137_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_137_1 : PLift (rest 74 137 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_137_1 : rest 74 137 11 = true := vizMemCalc_run_74_137_1.down
theorem row_74_137 : Rows 74 137 138 := single (bind run_74_137_0 run_74_137_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_62_0 : PLift (cut 76 62 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_62_0 : cut 76 62 0 29 = true := vizMemCalc_run_76_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_62_1 : PLift (cut 76 62 29 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_62_1 : cut 76 62 29 20 = true := vizMemCalc_run_76_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_62_2 : PLift (rest 76 62 49 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_62_2 : rest 76 62 49 = true := vizMemCalc_run_76_62_2.down
theorem row_76_62 : Rows 76 62 63 := single (bind run_76_62_0 (bind run_76_62_1 run_76_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_11_0 : PLift (cut 77 11 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_11_0 : cut 77 11 0 3 = true := vizMemCalc_run_77_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_11_1 : PLift (cut 77 11 3 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_11_1 : cut 77 11 3 4 = true := vizMemCalc_run_77_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_11_2 : PLift (rest 77 11 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_11_2 : rest 77 11 7 = true := vizMemCalc_run_77_11_2.down
theorem row_77_11 : Rows 77 11 12 := single (bind run_77_11_0 (bind run_77_11_1 run_77_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_1_0 : PLift (rest 78 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_1_0 : rest 78 1 0 = true := vizMemCalc_run_78_1_0.down
theorem row_78_1 : Rows 78 1 2 := single run_78_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_33_0 : PLift (cut 79 33 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_33_0 : cut 79 33 0 16 = true := vizMemCalc_run_79_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_33_1 : PLift (rest 79 33 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_33_1 : rest 79 33 16 = true := vizMemCalc_run_79_33_1.down
theorem row_79_33 : Rows 79 33 34 := single (bind run_79_33_0 run_79_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_53 : PLift (many 79 53 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_53 : many 79 53 2 = true := vizMemCalc_run_79_53.down
theorem row_79_53 : Rows 79 53 55 := block run_79_53

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_16_0 : PLift (cut 82 16 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_16_0 : cut 82 16 0 17 = true := vizMemCalc_run_82_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_16_1 : PLift (cut 82 16 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_16_1 : cut 82 16 17 6 = true := vizMemCalc_run_82_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_16_2 : PLift (rest 82 16 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_16_2 : rest 82 16 23 = true := vizMemCalc_run_82_16_2.down
theorem row_82_16 : Rows 82 16 17 := single (bind run_82_16_0 (bind run_82_16_1 run_82_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_27_0 : PLift (cut 84 27 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_27_0 : cut 84 27 0 18 = true := vizMemCalc_run_84_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_27_1 : PLift (cut 84 27 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_27_1 : cut 84 27 18 4 = true := vizMemCalc_run_84_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_27_2 : PLift (cut 84 27 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_27_2 : cut 84 27 22 4 = true := vizMemCalc_run_84_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_27_3 : PLift (cut 84 27 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_27_3 : cut 84 27 26 6 = true := vizMemCalc_run_84_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_27_4 : PLift (cut 84 27 32 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_27_4 : cut 84 27 32 1 = true := vizMemCalc_run_84_27_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_27_5 : PLift (rest 84 27 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_27_5 : rest 84 27 33 = true := vizMemCalc_run_84_27_5.down
theorem row_84_27 : Rows 84 27 28 := single (bind run_84_27_0 (bind run_84_27_1 (bind run_84_27_2 (bind run_84_27_3 (bind run_84_27_4 run_84_27_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_100_0 : PLift (cut 84 100 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_100_0 : cut 84 100 0 6 = true := vizMemCalc_run_84_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_100_1 : PLift (rest 84 100 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_100_1 : rest 84 100 6 = true := vizMemCalc_run_84_100_1.down
theorem row_84_100 : Rows 84 100 101 := single (bind run_84_100_0 run_84_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_3 : PLift (many 86 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_3 : many 86 3 2 = true := vizMemCalc_run_86_3.down
theorem row_86_3 : Rows 86 3 5 := block run_86_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_23_0 : PLift (rest 86 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_23_0 : rest 86 23 0 = true := vizMemCalc_run_86_23_0.down
theorem row_86_23 : Rows 86 23 24 := single run_86_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_24_0 : PLift (cut 88 24 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_24_0 : cut 88 24 0 12 = true := vizMemCalc_run_88_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_24_1 : PLift (cut 88 24 12 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_24_1 : cut 88 24 12 7 = true := vizMemCalc_run_88_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_24_2 : PLift (cut 88 24 19 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_24_2 : cut 88 24 19 22 = true := vizMemCalc_run_88_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_24_3 : PLift (rest 88 24 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_24_3 : rest 88 24 41 = true := vizMemCalc_run_88_24_3.down
theorem row_88_24 : Rows 88 24 25 := single (bind run_88_24_0 (bind run_88_24_1 (bind run_88_24_2 run_88_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_0 : PLift (cut 88 29 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_29_0 : cut 88 29 0 13 = true := vizMemCalc_run_88_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_1 : PLift (cut 88 29 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_29_1 : cut 88 29 13 6 = true := vizMemCalc_run_88_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_2 : PLift (cut 88 29 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_29_2 : cut 88 29 19 4 = true := vizMemCalc_run_88_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_3 : PLift (cut 88 29 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_29_3 : cut 88 29 23 5 = true := vizMemCalc_run_88_29_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_4 : PLift (cut 88 29 28 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_29_4 : cut 88 29 28 10 = true := vizMemCalc_run_88_29_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_5 : PLift (cut 88 29 38 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_29_5 : cut 88 29 38 2 = true := vizMemCalc_run_88_29_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_6 : PLift (cut 88 29 40 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_29_6 : cut 88 29 40 3 = true := vizMemCalc_run_88_29_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_29_7 : PLift (rest 88 29 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_29_7 : rest 88 29 43 = true := vizMemCalc_run_88_29_7.down
theorem row_88_29 : Rows 88 29 30 := single (bind run_88_29_0 (bind run_88_29_1 (bind run_88_29_2 (bind run_88_29_3 (bind run_88_29_4 (bind run_88_29_5 (bind run_88_29_6 run_88_29_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_5_0 : PLift (cut 89 5 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_5_0 : cut 89 5 0 10 = true := vizMemCalc_run_89_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_5_1 : PLift (rest 89 5 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_5_1 : rest 89 5 10 = true := vizMemCalc_run_89_5_1.down
theorem row_89_5 : Rows 89 5 6 := single (bind run_89_5_0 run_89_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_10_0 : PLift (cut 97 10 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_10_0 : cut 97 10 0 3 = true := vizMemCalc_run_97_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_10_1 : PLift (cut 97 10 3 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_10_1 : cut 97 10 3 7 = true := vizMemCalc_run_97_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_10_2 : PLift (rest 97 10 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_10_2 : rest 97 10 10 = true := vizMemCalc_run_97_10_2.down
theorem row_97_10 : Rows 97 10 11 := single (bind run_97_10_0 (bind run_97_10_1 run_97_10_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_46_0 : PLift (cut 98 46 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_46_0 : cut 98 46 0 13 = true := vizMemCalc_run_98_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_46_1 : PLift (cut 98 46 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_46_1 : cut 98 46 13 6 = true := vizMemCalc_run_98_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_46_2 : PLift (cut 98 46 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_46_2 : cut 98 46 19 6 = true := vizMemCalc_run_98_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_46_3 : PLift (cut 98 46 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_46_3 : cut 98 46 25 4 = true := vizMemCalc_run_98_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_46_4 : PLift (rest 98 46 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_46_4 : rest 98 46 29 = true := vizMemCalc_run_98_46_4.down
theorem row_98_46 : Rows 98 46 47 := single (bind run_98_46_0 (bind run_98_46_1 (bind run_98_46_2 (bind run_98_46_3 run_98_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_45 : PLift (many 100 45 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_100_45 : many 100 45 9 = true := vizMemCalc_run_100_45.down
theorem row_100_45 : Rows 100 45 54 := block run_100_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_24_0 : PLift (rest 102 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_24_0 : rest 102 24 0 = true := vizMemCalc_run_102_24_0.down
theorem row_102_24 : Rows 102 24 25 := single run_102_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_73_0 : PLift (cut 102 73 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_73_0 : cut 102 73 0 12 = true := vizMemCalc_run_102_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_73_1 : PLift (rest 102 73 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_73_1 : rest 102 73 12 = true := vizMemCalc_run_102_73_1.down
theorem row_102_73 : Rows 102 73 74 := single (bind run_102_73_0 run_102_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_0 : PLift (many 110 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_110_0 : many 110 0 3 = true := vizMemCalc_run_110_0.down
theorem row_110_0 : Rows 110 0 3 := block run_110_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_6 : PLift (many 110 6 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_110_6 : many 110 6 4 = true := vizMemCalc_run_110_6.down
theorem row_110_6 : Rows 110 6 10 := block run_110_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_15 : PLift (many 115 15 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_15 : many 115 15 3 = true := vizMemCalc_run_115_15.down
theorem row_115_15 : Rows 115 15 18 := block run_115_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_61_0 : PLift (cut 118 61 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_61_0 : cut 118 61 0 21 = true := vizMemCalc_run_118_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_61_1 : PLift (cut 118 61 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_61_1 : cut 118 61 21 4 = true := vizMemCalc_run_118_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_61_2 : PLift (cut 118 61 25 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_61_2 : cut 118 61 25 16 = true := vizMemCalc_run_118_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_61_3 : PLift (rest 118 61 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_61_3 : rest 118 61 41 = true := vizMemCalc_run_118_61_3.down
theorem row_118_61 : Rows 118 61 62 := single (bind run_118_61_0 (bind run_118_61_1 (bind run_118_61_2 run_118_61_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_2_0 : PLift (cut 119 2 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_2_0 : cut 119 2 0 12 = true := vizMemCalc_run_119_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_2_1 : PLift (cut 119 2 12 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_2_1 : cut 119 2 12 23 = true := vizMemCalc_run_119_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_2_2 : PLift (rest 119 2 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_2_2 : rest 119 2 35 = true := vizMemCalc_run_119_2_2.down
theorem row_119_2 : Rows 119 2 3 := single (bind run_119_2_0 (bind run_119_2_1 run_119_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_5_0 : PLift (rest 119 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_5_0 : rest 119 5 0 = true := vizMemCalc_run_119_5_0.down
theorem row_119_5 : Rows 119 5 6 := single run_119_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_46_0 : PLift (cut 119 46 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_46_0 : cut 119 46 0 13 = true := vizMemCalc_run_119_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_46_1 : PLift (cut 119 46 13 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_46_1 : cut 119 46 13 26 = true := vizMemCalc_run_119_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_46_2 : PLift (rest 119 46 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_46_2 : rest 119 46 39 = true := vizMemCalc_run_119_46_2.down
theorem row_119_46 : Rows 119 46 47 := single (bind run_119_46_0 (bind run_119_46_1 run_119_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_110 : PLift (many 119 110 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_119_110 : many 119 110 2 = true := vizMemCalc_run_119_110.down
theorem row_119_110 : Rows 119 110 112 := block run_119_110

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_124_0 : PLift (cut 119 124 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_124_0 : cut 119 124 0 12 = true := vizMemCalc_run_119_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_124_1 : PLift (rest 119 124 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_124_1 : rest 119 124 12 = true := vizMemCalc_run_119_124_1.down
theorem row_119_124 : Rows 119 124 125 := single (bind run_119_124_0 run_119_124_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_9_0 : PLift (rest 122 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_9_0 : rest 122 9 0 = true := vizMemCalc_run_122_9_0.down
theorem row_122_9 : Rows 122 9 10 := single run_122_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_103_0 : PLift (rest 122 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_103_0 : rest 122 103 0 = true := vizMemCalc_run_122_103_0.down
theorem row_122_103 : Rows 122 103 104 := single run_122_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_20_0 : PLift (cut 123 20 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_20_0 : cut 123 20 0 8 = true := vizMemCalc_run_123_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_20_1 : PLift (rest 123 20 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_20_1 : rest 123 20 8 = true := vizMemCalc_run_123_20_1.down
theorem row_123_20 : Rows 123 20 21 := single (bind run_123_20_0 run_123_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_14 : PLift (many 124 14 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_14 : many 124 14 2 = true := vizMemCalc_run_124_14.down
theorem row_124_14 : Rows 124 14 16 := block run_124_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_45_0 : PLift (cut 124 45 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_45_0 : cut 124 45 0 9 = true := vizMemCalc_run_124_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_45_1 : PLift (cut 124 45 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_45_1 : cut 124 45 9 10 = true := vizMemCalc_run_124_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_45_2 : PLift (rest 124 45 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_45_2 : rest 124 45 19 = true := vizMemCalc_run_124_45_2.down
theorem row_124_45 : Rows 124 45 46 := single (bind run_124_45_0 (bind run_124_45_1 run_124_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_47_0 : PLift (cut 124 47 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_47_0 : cut 124 47 0 16 = true := vizMemCalc_run_124_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_47_1 : PLift (rest 124 47 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_47_1 : rest 124 47 16 = true := vizMemCalc_run_124_47_1.down
theorem row_124_47 : Rows 124 47 48 := single (bind run_124_47_0 run_124_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_55_0 : PLift (cut 124 55 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_55_0 : cut 124 55 0 3 = true := vizMemCalc_run_124_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_55_1 : PLift (rest 124 55 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_55_1 : rest 124 55 3 = true := vizMemCalc_run_124_55_1.down
theorem row_124_55 : Rows 124 55 56 := single (bind run_124_55_0 run_124_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_112_0 : PLift (cut 125 112 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_112_0 : cut 125 112 0 9 = true := vizMemCalc_run_125_112_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_112_1 : PLift (rest 125 112 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_112_1 : rest 125 112 9 = true := vizMemCalc_run_125_112_1.down
theorem row_125_112 : Rows 125 112 113 := single (bind run_125_112_0 run_125_112_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_26_0 : PLift (cut 126 26 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_26_0 : cut 126 26 0 14 = true := vizMemCalc_run_126_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_26_1 : PLift (rest 126 26 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_26_1 : rest 126 26 14 = true := vizMemCalc_run_126_26_1.down
theorem row_126_26 : Rows 126 26 27 := single (bind run_126_26_0 run_126_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_55_0 : PLift (rest 127 55 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_55_0 : rest 127 55 0 = true := vizMemCalc_run_127_55_0.down
theorem row_127_55 : Rows 127 55 56 := single run_127_55_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_64_0 : PLift (rest 127 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_64_0 : rest 127 64 0 = true := vizMemCalc_run_127_64_0.down
theorem row_127_64 : Rows 127 64 65 := single run_127_64_0


end KTen.SupportBatch
