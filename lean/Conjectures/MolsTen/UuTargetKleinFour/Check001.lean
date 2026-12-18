import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_21_0 : PLift (cut 28 21 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_21_0 : cut 28 21 0 30 = true := vizMemCalc_run_28_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_21_1 : PLift (rest 28 21 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_21_1 : rest 28 21 30 = true := vizMemCalc_run_28_21_1.down
theorem row_28_21 : Rows 28 21 22 := single (bind run_28_21_0 run_28_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_3_0 : PLift (rest 36 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_3_0 : rest 36 3 0 = true := vizMemCalc_run_36_3_0.down
theorem row_36_3 : Rows 36 3 4 := single run_36_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_44_0 : PLift (cut 36 44 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_44_0 : cut 36 44 0 6 = true := vizMemCalc_run_36_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_44_1 : PLift (rest 36 44 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_44_1 : rest 36 44 6 = true := vizMemCalc_run_36_44_1.down
theorem row_36_44 : Rows 36 44 45 := single (bind run_36_44_0 run_36_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_7 : PLift (many 40 7 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_40_7 : many 40 7 3 = true := vizMemCalc_run_40_7.down
theorem row_40_7 : Rows 40 7 10 := block run_40_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_11_0 : PLift (rest 40 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_40_11_0 : rest 40 11 0 = true := vizMemCalc_run_40_11_0.down
theorem row_40_11 : Rows 40 11 12 := single run_40_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_28_0 : PLift (cut 45 28 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_28_0 : cut 45 28 0 11 = true := vizMemCalc_run_45_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_28_1 : PLift (cut 45 28 11 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_28_1 : cut 45 28 11 14 = true := vizMemCalc_run_45_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_28_2 : PLift (rest 45 28 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_28_2 : rest 45 28 25 = true := vizMemCalc_run_45_28_2.down
theorem row_45_28 : Rows 45 28 29 := single (bind run_45_28_0 (bind run_45_28_1 run_45_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_33_0 : PLift (cut 45 33 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_33_0 : cut 45 33 0 27 = true := vizMemCalc_run_45_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_33_1 : PLift (rest 45 33 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_33_1 : rest 45 33 27 = true := vizMemCalc_run_45_33_1.down
theorem row_45_33 : Rows 45 33 34 := single (bind run_45_33_0 run_45_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_89_0 : PLift (rest 45 89 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_89_0 : rest 45 89 0 = true := vizMemCalc_run_45_89_0.down
theorem row_45_89 : Rows 45 89 90 := single run_45_89_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_54_0 : PLift (cut 46 54 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_54_0 : cut 46 54 0 7 = true := vizMemCalc_run_46_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_54_1 : PLift (cut 46 54 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_54_1 : cut 46 54 7 2 = true := vizMemCalc_run_46_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_54_2 : PLift (rest 46 54 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_54_2 : rest 46 54 9 = true := vizMemCalc_run_46_54_2.down
theorem row_46_54 : Rows 46 54 55 := single (bind run_46_54_0 (bind run_46_54_1 run_46_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_57_0 : PLift (cut 46 57 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_57_0 : cut 46 57 0 14 = true := vizMemCalc_run_46_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_57_1 : PLift (cut 46 57 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_57_1 : cut 46 57 14 13 = true := vizMemCalc_run_46_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_57_2 : PLift (rest 46 57 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_57_2 : rest 46 57 27 = true := vizMemCalc_run_46_57_2.down
theorem row_46_57 : Rows 46 57 58 := single (bind run_46_57_0 (bind run_46_57_1 run_46_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_22_0 : PLift (cut 48 22 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_22_0 : cut 48 22 0 33 = true := vizMemCalc_run_48_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_22_1 : PLift (rest 48 22 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_22_1 : rest 48 22 33 = true := vizMemCalc_run_48_22_1.down
theorem row_48_22 : Rows 48 22 23 := single (bind run_48_22_0 run_48_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_29_0 : PLift (rest 48 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_29_0 : rest 48 29 0 = true := vizMemCalc_run_48_29_0.down
theorem row_48_29 : Rows 48 29 30 := single run_48_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_90 : PLift (many 48 90 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_90 : many 48 90 4 = true := vizMemCalc_run_48_90.down
theorem row_48_90 : Rows 48 90 94 := block run_48_90

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_117_0 : PLift (cut 48 117 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_117_0 : cut 48 117 0 8 = true := vizMemCalc_run_48_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_117_1 : PLift (rest 48 117 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_117_1 : rest 48 117 8 = true := vizMemCalc_run_48_117_1.down
theorem row_48_117 : Rows 48 117 118 := single (bind run_48_117_0 run_48_117_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_15_0 : PLift (cut 49 15 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_15_0 : cut 49 15 0 24 = true := vizMemCalc_run_49_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_15_1 : PLift (rest 49 15 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_15_1 : rest 49 15 24 = true := vizMemCalc_run_49_15_1.down
theorem row_49_15 : Rows 49 15 16 := single (bind run_49_15_0 run_49_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_87_0 : PLift (cut 49 87 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_87_0 : cut 49 87 0 15 = true := vizMemCalc_run_49_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_87_1 : PLift (cut 49 87 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_87_1 : cut 49 87 15 9 = true := vizMemCalc_run_49_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_87_2 : PLift (cut 49 87 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_87_2 : cut 49 87 24 4 = true := vizMemCalc_run_49_87_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_87_3 : PLift (rest 49 87 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_87_3 : rest 49 87 28 = true := vizMemCalc_run_49_87_3.down
theorem row_49_87 : Rows 49 87 88 := single (bind run_49_87_0 (bind run_49_87_1 (bind run_49_87_2 run_49_87_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_38_0 : PLift (cut 50 38 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_38_0 : cut 50 38 0 19 = true := vizMemCalc_run_50_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_38_1 : PLift (cut 50 38 19 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_38_1 : cut 50 38 19 11 = true := vizMemCalc_run_50_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_38_2 : PLift (cut 50 38 30 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_38_2 : cut 50 38 30 1 = true := vizMemCalc_run_50_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_38_3 : PLift (cut 50 38 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_38_3 : cut 50 38 31 1 = true := vizMemCalc_run_50_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_38_4 : PLift (cut 50 38 32 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_38_4 : cut 50 38 32 6 = true := vizMemCalc_run_50_38_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_38_5 : PLift (rest 50 38 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_38_5 : rest 50 38 38 = true := vizMemCalc_run_50_38_5.down
theorem row_50_38 : Rows 50 38 39 := single (bind run_50_38_0 (bind run_50_38_1 (bind run_50_38_2 (bind run_50_38_3 (bind run_50_38_4 run_50_38_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_0 : PLift (cut 50 55 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_0 : cut 50 55 0 2 = true := vizMemCalc_run_50_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_1 : PLift (cut 50 55 2 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_1 : cut 50 55 2 2 = true := vizMemCalc_run_50_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_2 : PLift (cut 50 55 4 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_2 : cut 50 55 4 9 = true := vizMemCalc_run_50_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_3 : PLift (cut 50 55 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_3 : cut 50 55 13 4 = true := vizMemCalc_run_50_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_4 : PLift (cut 50 55 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_4 : cut 50 55 17 1 = true := vizMemCalc_run_50_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_5 : PLift (cut 50 55 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_5 : cut 50 55 18 8 = true := vizMemCalc_run_50_55_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_6 : PLift (cut 50 55 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_6 : cut 50 55 26 4 = true := vizMemCalc_run_50_55_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_7 : PLift (cut 50 55 30 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_7 : cut 50 55 30 3 = true := vizMemCalc_run_50_55_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_8 : PLift (cut 50 55 33 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_8 : cut 50 55 33 2 = true := vizMemCalc_run_50_55_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_9 : PLift (cut 50 55 35 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_9 : cut 50 55 35 1 = true := vizMemCalc_run_50_55_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_10 : PLift (cut 50 55 36 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_10 : cut 50 55 36 1 = true := vizMemCalc_run_50_55_10.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_11 : PLift (cut 50 55 37 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_55_11 : cut 50 55 37 5 = true := vizMemCalc_run_50_55_11.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_55_12 : PLift (rest 50 55 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_55_12 : rest 50 55 42 = true := vizMemCalc_run_50_55_12.down
theorem row_50_55 : Rows 50 55 56 := single (bind run_50_55_0 (bind run_50_55_1 (bind run_50_55_2 (bind run_50_55_3 (bind run_50_55_4 (bind run_50_55_5 (bind run_50_55_6 (bind run_50_55_7 (bind run_50_55_8 (bind run_50_55_9 (bind run_50_55_10 (bind run_50_55_11 run_50_55_12))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_67_0 : PLift (rest 50 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_67_0 : rest 50 67 0 = true := vizMemCalc_run_50_67_0.down
theorem row_50_67 : Rows 50 67 68 := single run_50_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_50_0 : PLift (cut 51 50 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_50_0 : cut 51 50 0 10 = true := vizMemCalc_run_51_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_50_1 : PLift (cut 51 50 10 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_50_1 : cut 51 50 10 25 = true := vizMemCalc_run_51_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_50_2 : PLift (rest 51 50 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_50_2 : rest 51 50 35 = true := vizMemCalc_run_51_50_2.down
theorem row_51_50 : Rows 51 50 51 := single (bind run_51_50_0 (bind run_51_50_1 run_51_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_58_0 : PLift (cut 51 58 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_58_0 : cut 51 58 0 28 = true := vizMemCalc_run_51_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_58_1 : PLift (rest 51 58 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_58_1 : rest 51 58 28 = true := vizMemCalc_run_51_58_1.down
theorem row_51_58 : Rows 51 58 59 := single (bind run_51_58_0 run_51_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_75_0 : PLift (rest 51 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_75_0 : rest 51 75 0 = true := vizMemCalc_run_51_75_0.down
theorem row_51_75 : Rows 51 75 76 := single run_51_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_41_0 : PLift (cut 52 41 0 47 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_41_0 : cut 52 41 0 47 = true := vizMemCalc_run_52_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_41_1 : PLift (rest 52 41 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_41_1 : rest 52 41 47 = true := vizMemCalc_run_52_41_1.down
theorem row_52_41 : Rows 52 41 42 := single (bind run_52_41_0 run_52_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_52_0 : PLift (cut 52 52 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_52_0 : cut 52 52 0 36 = true := vizMemCalc_run_52_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_52_1 : PLift (rest 52 52 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_52_1 : rest 52 52 36 = true := vizMemCalc_run_52_52_1.down
theorem row_52_52 : Rows 52 52 53 := single (bind run_52_52_0 run_52_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_77_0 : PLift (rest 55 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_77_0 : rest 55 77 0 = true := vizMemCalc_run_55_77_0.down
theorem row_55_77 : Rows 55 77 78 := single run_55_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_72_0 : PLift (cut 59 72 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_72_0 : cut 59 72 0 22 = true := vizMemCalc_run_59_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_72_1 : PLift (rest 59 72 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_72_1 : rest 59 72 22 = true := vizMemCalc_run_59_72_1.down
theorem row_59_72 : Rows 59 72 73 := single (bind run_59_72_0 run_59_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_107_0 : PLift (cut 59 107 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_107_0 : cut 59 107 0 7 = true := vizMemCalc_run_59_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_107_1 : PLift (cut 59 107 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_107_1 : cut 59 107 7 5 = true := vizMemCalc_run_59_107_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_107_2 : PLift (rest 59 107 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_107_2 : rest 59 107 12 = true := vizMemCalc_run_59_107_2.down
theorem row_59_107 : Rows 59 107 108 := single (bind run_59_107_0 (bind run_59_107_1 run_59_107_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_22 : PLift (many 65 22 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_22 : many 65 22 4 = true := vizMemCalc_run_65_22.down
theorem row_65_22 : Rows 65 22 26 := block run_65_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_29 : PLift (many 68 29 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_29 : many 68 29 3 = true := vizMemCalc_run_68_29.down
theorem row_68_29 : Rows 68 29 32 := block run_68_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_54_0 : PLift (rest 68 54 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_54_0 : rest 68 54 0 = true := vizMemCalc_run_68_54_0.down
theorem row_68_54 : Rows 68 54 55 := single run_68_54_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_11_0 : PLift (rest 71 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_11_0 : rest 71 11 0 = true := vizMemCalc_run_71_11_0.down
theorem row_71_11 : Rows 71 11 12 := single run_71_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_61_0 : PLift (cut 71 61 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_61_0 : cut 71 61 0 26 = true := vizMemCalc_run_71_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_61_1 : PLift (rest 71 61 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_61_1 : rest 71 61 26 = true := vizMemCalc_run_71_61_1.down
theorem row_71_61 : Rows 71 61 62 := single (bind run_71_61_0 run_71_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_103 : PLift (many 72 103 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_103 : many 72 103 2 = true := vizMemCalc_run_72_103.down
theorem row_72_103 : Rows 72 103 105 := block run_72_103

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_78_0 : PLift (cut 73 78 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_78_0 : cut 73 78 0 11 = true := vizMemCalc_run_73_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_78_1 : PLift (cut 73 78 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_78_1 : cut 73 78 11 4 = true := vizMemCalc_run_73_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_78_2 : PLift (rest 73 78 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_78_2 : rest 73 78 15 = true := vizMemCalc_run_73_78_2.down
theorem row_73_78 : Rows 73 78 79 := single (bind run_73_78_0 (bind run_73_78_1 run_73_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_93_0 : PLift (rest 73 93 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_93_0 : rest 73 93 0 = true := vizMemCalc_run_73_93_0.down
theorem row_73_93 : Rows 73 93 94 := single run_73_93_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_125 : PLift (many 73 125 27 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_125 : many 73 125 27 = true := vizMemCalc_run_73_125.down
theorem row_73_125 : Rows 73 125 152 := block run_73_125

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_59_0 : PLift (cut 74 59 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_59_0 : cut 74 59 0 29 = true := vizMemCalc_run_74_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_59_1 : PLift (cut 74 59 29 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_59_1 : cut 74 59 29 9 = true := vizMemCalc_run_74_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_59_2 : PLift (cut 74 59 38 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_59_2 : cut 74 59 38 11 = true := vizMemCalc_run_74_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_59_3 : PLift (rest 74 59 49 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_59_3 : rest 74 59 49 = true := vizMemCalc_run_74_59_3.down
theorem row_74_59 : Rows 74 59 60 := single (bind run_74_59_0 (bind run_74_59_1 (bind run_74_59_2 run_74_59_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_124_0 : PLift (rest 74 124 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_124_0 : rest 74 124 0 = true := vizMemCalc_run_74_124_0.down
theorem row_74_124 : Rows 74 124 125 := single run_74_124_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_132_0 : PLift (cut 74 132 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_132_0 : cut 74 132 0 7 = true := vizMemCalc_run_74_132_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_132_1 : PLift (rest 74 132 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_132_1 : rest 74 132 7 = true := vizMemCalc_run_74_132_1.down
theorem row_74_132 : Rows 74 132 133 := single (bind run_74_132_0 run_74_132_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_52_0 : PLift (cut 75 52 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_52_0 : cut 75 52 0 9 = true := vizMemCalc_run_75_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_52_1 : PLift (cut 75 52 9 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_52_1 : cut 75 52 9 14 = true := vizMemCalc_run_75_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_52_2 : PLift (cut 75 52 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_52_2 : cut 75 52 23 15 = true := vizMemCalc_run_75_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_52_3 : PLift (rest 75 52 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_52_3 : rest 75 52 38 = true := vizMemCalc_run_75_52_3.down
theorem row_75_52 : Rows 75 52 53 := single (bind run_75_52_0 (bind run_75_52_1 (bind run_75_52_2 run_75_52_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_57_0 : PLift (cut 75 57 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_57_0 : cut 75 57 0 30 = true := vizMemCalc_run_75_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_57_1 : PLift (cut 75 57 30 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_57_1 : cut 75 57 30 8 = true := vizMemCalc_run_75_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_57_2 : PLift (rest 75 57 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_57_2 : rest 75 57 38 = true := vizMemCalc_run_75_57_2.down
theorem row_75_57 : Rows 75 57 58 := single (bind run_75_57_0 (bind run_75_57_1 run_75_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_40_0 : PLift (cut 76 40 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_40_0 : cut 76 40 0 20 = true := vizMemCalc_run_76_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_40_1 : PLift (cut 76 40 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_40_1 : cut 76 40 20 7 = true := vizMemCalc_run_76_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_40_2 : PLift (cut 76 40 27 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_40_2 : cut 76 40 27 12 = true := vizMemCalc_run_76_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_40_3 : PLift (cut 76 40 39 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_40_3 : cut 76 40 39 5 = true := vizMemCalc_run_76_40_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_40_4 : PLift (rest 76 40 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_40_4 : rest 76 40 44 = true := vizMemCalc_run_76_40_4.down
theorem row_76_40 : Rows 76 40 41 := single (bind run_76_40_0 (bind run_76_40_1 (bind run_76_40_2 (bind run_76_40_3 run_76_40_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_2 : PLift (many 77 2 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_2 : many 77 2 2 = true := vizMemCalc_run_77_2.down
theorem row_77_2 : Rows 77 2 4 := block run_77_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_2_0 : PLift (rest 79 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_2_0 : rest 79 2 0 = true := vizMemCalc_run_79_2_0.down
theorem row_79_2 : Rows 79 2 3 := single run_79_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_38_0 : PLift (cut 79 38 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_38_0 : cut 79 38 0 8 = true := vizMemCalc_run_79_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_38_1 : PLift (cut 79 38 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_38_1 : cut 79 38 8 4 = true := vizMemCalc_run_79_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_38_2 : PLift (rest 79 38 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_38_2 : rest 79 38 12 = true := vizMemCalc_run_79_38_2.down
theorem row_79_38 : Rows 79 38 39 := single (bind run_79_38_0 (bind run_79_38_1 run_79_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_15_0 : PLift (rest 80 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_15_0 : rest 80 15 0 = true := vizMemCalc_run_80_15_0.down
theorem row_80_15 : Rows 80 15 16 := single run_80_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_33_0 : PLift (cut 80 33 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_33_0 : cut 80 33 0 12 = true := vizMemCalc_run_80_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_33_1 : PLift (cut 80 33 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_33_1 : cut 80 33 12 11 = true := vizMemCalc_run_80_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_33_2 : PLift (rest 80 33 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_33_2 : rest 80 33 23 = true := vizMemCalc_run_80_33_2.down
theorem row_80_33 : Rows 80 33 34 := single (bind run_80_33_0 (bind run_80_33_1 run_80_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_45_0 : PLift (rest 81 45 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_45_0 : rest 81 45 0 = true := vizMemCalc_run_81_45_0.down
theorem row_81_45 : Rows 81 45 46 := single run_81_45_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_59_0 : PLift (rest 81 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_59_0 : rest 81 59 0 = true := vizMemCalc_run_81_59_0.down
theorem row_81_59 : Rows 81 59 60 := single run_81_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_60_0 : PLift (cut 84 60 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_60_0 : cut 84 60 0 11 = true := vizMemCalc_run_84_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_60_1 : PLift (cut 84 60 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_60_1 : cut 84 60 11 8 = true := vizMemCalc_run_84_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_60_2 : PLift (cut 84 60 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_60_2 : cut 84 60 19 4 = true := vizMemCalc_run_84_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_60_3 : PLift (cut 84 60 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_60_3 : cut 84 60 23 11 = true := vizMemCalc_run_84_60_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_60_4 : PLift (rest 84 60 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_60_4 : rest 84 60 34 = true := vizMemCalc_run_84_60_4.down
theorem row_84_60 : Rows 84 60 61 := single (bind run_84_60_0 (bind run_84_60_1 (bind run_84_60_2 (bind run_84_60_3 run_84_60_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_15_0 : PLift (rest 86 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_15_0 : rest 86 15 0 = true := vizMemCalc_run_86_15_0.down
theorem row_86_15 : Rows 86 15 16 := single run_86_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_20_0 : PLift (cut 86 20 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_20_0 : cut 86 20 0 2 = true := vizMemCalc_run_86_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_20_1 : PLift (cut 86 20 2 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_20_1 : cut 86 20 2 8 = true := vizMemCalc_run_86_20_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_20_2 : PLift (rest 86 20 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_20_2 : rest 86 20 10 = true := vizMemCalc_run_86_20_2.down
theorem row_86_20 : Rows 86 20 21 := single (bind run_86_20_0 (bind run_86_20_1 run_86_20_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_33_0 : PLift (cut 86 33 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_33_0 : cut 86 33 0 10 = true := vizMemCalc_run_86_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_33_1 : PLift (rest 86 33 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_33_1 : rest 86 33 10 = true := vizMemCalc_run_86_33_1.down
theorem row_86_33 : Rows 86 33 34 := single (bind run_86_33_0 run_86_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_101_0 : PLift (cut 89 101 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_101_0 : cut 89 101 0 7 = true := vizMemCalc_run_89_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_101_1 : PLift (rest 89 101 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_101_1 : rest 89 101 7 = true := vizMemCalc_run_89_101_1.down
theorem row_89_101 : Rows 89 101 102 := single (bind run_89_101_0 run_89_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_125_0 : PLift (cut 90 125 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_125_0 : cut 90 125 0 6 = true := vizMemCalc_run_90_125_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_125_1 : PLift (cut 90 125 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_125_1 : cut 90 125 6 4 = true := vizMemCalc_run_90_125_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_125_2 : PLift (rest 90 125 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_125_2 : rest 90 125 10 = true := vizMemCalc_run_90_125_2.down
theorem row_90_125 : Rows 90 125 126 := single (bind run_90_125_0 (bind run_90_125_1 run_90_125_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_14_0 : PLift (rest 93 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_14_0 : rest 93 14 0 = true := vizMemCalc_run_93_14_0.down
theorem row_93_14 : Rows 93 14 15 := single run_93_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_74_0 : PLift (cut 98 74 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_74_0 : cut 98 74 0 3 = true := vizMemCalc_run_98_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_74_1 : PLift (cut 98 74 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_74_1 : cut 98 74 3 3 = true := vizMemCalc_run_98_74_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_74_2 : PLift (cut 98 74 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_74_2 : cut 98 74 6 5 = true := vizMemCalc_run_98_74_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_74_3 : PLift (rest 98 74 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_74_3 : rest 98 74 11 = true := vizMemCalc_run_98_74_3.down
theorem row_98_74 : Rows 98 74 75 := single (bind run_98_74_0 (bind run_98_74_1 (bind run_98_74_2 run_98_74_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_83_0 : PLift (cut 98 83 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_83_0 : cut 98 83 0 6 = true := vizMemCalc_run_98_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_83_1 : PLift (cut 98 83 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_83_1 : cut 98 83 6 2 = true := vizMemCalc_run_98_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_83_2 : PLift (cut 98 83 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_83_2 : cut 98 83 8 3 = true := vizMemCalc_run_98_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_83_3 : PLift (cut 98 83 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_83_3 : cut 98 83 11 5 = true := vizMemCalc_run_98_83_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_83_4 : PLift (rest 98 83 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_83_4 : rest 98 83 16 = true := vizMemCalc_run_98_83_4.down
theorem row_98_83 : Rows 98 83 84 := single (bind run_98_83_0 (bind run_98_83_1 (bind run_98_83_2 (bind run_98_83_3 run_98_83_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_51_0 : PLift (cut 101 51 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_51_0 : cut 101 51 0 6 = true := vizMemCalc_run_101_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_51_1 : PLift (cut 101 51 6 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_51_1 : cut 101 51 6 12 = true := vizMemCalc_run_101_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_51_2 : PLift (cut 101 51 18 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_51_2 : cut 101 51 18 18 = true := vizMemCalc_run_101_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_51_3 : PLift (rest 101 51 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_51_3 : rest 101 51 36 = true := vizMemCalc_run_101_51_3.down
theorem row_101_51 : Rows 101 51 52 := single (bind run_101_51_0 (bind run_101_51_1 (bind run_101_51_2 run_101_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_51_0 : PLift (cut 102 51 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_51_0 : cut 102 51 0 28 = true := vizMemCalc_run_102_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_51_1 : PLift (rest 102 51 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_51_1 : rest 102 51 28 = true := vizMemCalc_run_102_51_1.down
theorem row_102_51 : Rows 102 51 52 := single (bind run_102_51_0 run_102_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_108_0 : PLift (cut 102 108 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_108_0 : cut 102 108 0 7 = true := vizMemCalc_run_102_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_108_1 : PLift (rest 102 108 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_108_1 : rest 102 108 7 = true := vizMemCalc_run_102_108_1.down
theorem row_102_108 : Rows 102 108 109 := single (bind run_102_108_0 run_102_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_0_0 : PLift (rest 105 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_0_0 : rest 105 0 0 = true := vizMemCalc_run_105_0_0.down
theorem row_105_0 : Rows 105 0 1 := single run_105_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_1_0 : PLift (cut 105 1 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_1_0 : cut 105 1 0 12 = true := vizMemCalc_run_105_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_1_1 : PLift (cut 105 1 12 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_1_1 : cut 105 1 12 15 = true := vizMemCalc_run_105_1_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_1_2 : PLift (cut 105 1 27 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_1_2 : cut 105 1 27 1 = true := vizMemCalc_run_105_1_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_1_3 : PLift (cut 105 1 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_1_3 : cut 105 1 28 4 = true := vizMemCalc_run_105_1_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_1_4 : PLift (rest 105 1 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_1_4 : rest 105 1 32 = true := vizMemCalc_run_105_1_4.down
theorem row_105_1 : Rows 105 1 2 := single (bind run_105_1_0 (bind run_105_1_1 (bind run_105_1_2 (bind run_105_1_3 run_105_1_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_29_0 : PLift (rest 109 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_29_0 : rest 109 29 0 = true := vizMemCalc_run_109_29_0.down
theorem row_109_29 : Rows 109 29 30 := single run_109_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_75_0 : PLift (cut 118 75 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_75_0 : cut 118 75 0 17 = true := vizMemCalc_run_118_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_75_1 : PLift (rest 118 75 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_75_1 : rest 118 75 17 = true := vizMemCalc_run_118_75_1.down
theorem row_118_75 : Rows 118 75 76 := single (bind run_118_75_0 run_118_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_4_0 : PLift (cut 119 4 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_4_0 : cut 119 4 0 18 = true := vizMemCalc_run_119_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_4_1 : PLift (cut 119 4 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_4_1 : cut 119 4 18 8 = true := vizMemCalc_run_119_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_4_2 : PLift (rest 119 4 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_4_2 : rest 119 4 26 = true := vizMemCalc_run_119_4_2.down
theorem row_119_4 : Rows 119 4 5 := single (bind run_119_4_0 (bind run_119_4_1 run_119_4_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_16_0 : PLift (rest 119 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_16_0 : rest 119 16 0 = true := vizMemCalc_run_119_16_0.down
theorem row_119_16 : Rows 119 16 17 := single run_119_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_17_0 : PLift (cut 119 17 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_17_0 : cut 119 17 0 18 = true := vizMemCalc_run_119_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_17_1 : PLift (rest 119 17 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_17_1 : rest 119 17 18 = true := vizMemCalc_run_119_17_1.down
theorem row_119_17 : Rows 119 17 18 := single (bind run_119_17_0 run_119_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_62_0 : PLift (cut 119 62 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_62_0 : cut 119 62 0 12 = true := vizMemCalc_run_119_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_62_1 : PLift (cut 119 62 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_62_1 : cut 119 62 12 10 = true := vizMemCalc_run_119_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_62_2 : PLift (cut 119 62 22 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_62_2 : cut 119 62 22 27 = true := vizMemCalc_run_119_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_62_3 : PLift (rest 119 62 49 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_62_3 : rest 119 62 49 = true := vizMemCalc_run_119_62_3.down
theorem row_119_62 : Rows 119 62 63 := single (bind run_119_62_0 (bind run_119_62_1 (bind run_119_62_2 run_119_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_43_0 : PLift (cut 122 43 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_43_0 : cut 122 43 0 16 = true := vizMemCalc_run_122_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_43_1 : PLift (rest 122 43 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_43_1 : rest 122 43 16 = true := vizMemCalc_run_122_43_1.down
theorem row_122_43 : Rows 122 43 44 := single (bind run_122_43_0 run_122_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_62_0 : PLift (cut 122 62 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_62_0 : cut 122 62 0 11 = true := vizMemCalc_run_122_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_62_1 : PLift (cut 122 62 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_62_1 : cut 122 62 11 11 = true := vizMemCalc_run_122_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_62_2 : PLift (rest 122 62 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_62_2 : rest 122 62 22 = true := vizMemCalc_run_122_62_2.down
theorem row_122_62 : Rows 122 62 63 := single (bind run_122_62_0 (bind run_122_62_1 run_122_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_82_0 : PLift (rest 124 82 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_82_0 : rest 124 82 0 = true := vizMemCalc_run_124_82_0.down
theorem row_124_82 : Rows 124 82 83 := single run_124_82_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_0_0 : PLift (rest 125 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_0_0 : rest 125 0 0 = true := vizMemCalc_run_125_0_0.down
theorem row_125_0 : Rows 125 0 1 := single run_125_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_52_0 : PLift (cut 125 52 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_52_0 : cut 125 52 0 21 = true := vizMemCalc_run_125_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_52_1 : PLift (cut 125 52 21 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_52_1 : cut 125 52 21 5 = true := vizMemCalc_run_125_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_52_2 : PLift (rest 125 52 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_52_2 : rest 125 52 26 = true := vizMemCalc_run_125_52_2.down
theorem row_125_52 : Rows 125 52 53 := single (bind run_125_52_0 (bind run_125_52_1 run_125_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_19_0 : PLift (cut 128 19 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_19_0 : cut 128 19 0 5 = true := vizMemCalc_run_128_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_19_1 : PLift (rest 128 19 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_19_1 : rest 128 19 5 = true := vizMemCalc_run_128_19_1.down
theorem row_128_19 : Rows 128 19 20 := single (bind run_128_19_0 run_128_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_63_0 : PLift (rest 128 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_63_0 : rest 128 63 0 = true := vizMemCalc_run_128_63_0.down
theorem row_128_63 : Rows 128 63 64 := single run_128_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_23_0 : PLift (rest 130 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_23_0 : rest 130 23 0 = true := vizMemCalc_run_130_23_0.down
theorem row_130_23 : Rows 130 23 24 := single run_130_23_0


end KTen.SupportBatch
