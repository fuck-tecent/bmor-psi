import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_33 : PLift (many 27 33 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_33 : many 27 33 3 = true := vizMemCalc_run_27_33.down
theorem row_27_33 : Rows 27 33 36 := block run_27_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_25_0 : PLift (rest 28 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_25_0 : rest 28 25 0 = true := vizMemCalc_run_28_25_0.down
theorem row_28_25 : Rows 28 25 26 := single run_28_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_30_6 : PLift (many 30 6 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_30_6 : many 30 6 10 = true := vizMemCalc_run_30_6.down
theorem row_30_6 : Rows 30 6 16 := block run_30_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_41_21 : PLift (many 41 21 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_41_21 : many 41 21 2 = true := vizMemCalc_run_41_21.down
theorem row_41_21 : Rows 41 21 23 := block run_41_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_43_10 : PLift (many 43 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_43_10 : many 43 10 2 = true := vizMemCalc_run_43_10.down
theorem row_43_10 : Rows 43 10 12 := block run_43_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_0 : PLift (cut 45 35 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_35_0 : cut 45 35 0 6 = true := vizMemCalc_run_45_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_1 : PLift (cut 45 35 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_35_1 : cut 45 35 6 2 = true := vizMemCalc_run_45_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_2 : PLift (cut 45 35 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_35_2 : cut 45 35 8 4 = true := vizMemCalc_run_45_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_3 : PLift (cut 45 35 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_35_3 : cut 45 35 12 5 = true := vizMemCalc_run_45_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_4 : PLift (cut 45 35 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_35_4 : cut 45 35 17 5 = true := vizMemCalc_run_45_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_5 : PLift (cut 45 35 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_35_5 : cut 45 35 22 3 = true := vizMemCalc_run_45_35_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_6 : PLift (cut 45 35 25 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_35_6 : cut 45 35 25 6 = true := vizMemCalc_run_45_35_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_35_7 : PLift (rest 45 35 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_35_7 : rest 45 35 31 = true := vizMemCalc_run_45_35_7.down
theorem row_45_35 : Rows 45 35 36 := single (bind run_45_35_0 (bind run_45_35_1 (bind run_45_35_2 (bind run_45_35_3 (bind run_45_35_4 (bind run_45_35_5 (bind run_45_35_6 run_45_35_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_0 : PLift (many 46 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_0 : many 46 0 2 = true := vizMemCalc_run_46_0.down
theorem row_46_0 : Rows 46 0 2 := block run_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_50_0 : PLift (cut 46 50 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_50_0 : cut 46 50 0 26 = true := vizMemCalc_run_46_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_50_1 : PLift (rest 46 50 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_50_1 : rest 46 50 26 = true := vizMemCalc_run_46_50_1.down
theorem row_46_50 : Rows 46 50 51 := single (bind run_46_50_0 run_46_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_78_0 : PLift (cut 46 78 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_78_0 : cut 46 78 0 6 = true := vizMemCalc_run_46_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_78_1 : PLift (cut 46 78 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_78_1 : cut 46 78 6 7 = true := vizMemCalc_run_46_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_78_2 : PLift (cut 46 78 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_78_2 : cut 46 78 13 7 = true := vizMemCalc_run_46_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_78_3 : PLift (rest 46 78 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_78_3 : rest 46 78 20 = true := vizMemCalc_run_46_78_3.down
theorem row_46_78 : Rows 46 78 79 := single (bind run_46_78_0 (bind run_46_78_1 (bind run_46_78_2 run_46_78_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_7_0 : PLift (cut 49 7 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_7_0 : cut 49 7 0 11 = true := vizMemCalc_run_49_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_7_1 : PLift (rest 49 7 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_7_1 : rest 49 7 11 = true := vizMemCalc_run_49_7_1.down
theorem row_49_7 : Rows 49 7 8 := single (bind run_49_7_0 run_49_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_39_0 : PLift (cut 49 39 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_39_0 : cut 49 39 0 18 = true := vizMemCalc_run_49_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_39_1 : PLift (cut 49 39 18 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_39_1 : cut 49 39 18 15 = true := vizMemCalc_run_49_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_39_2 : PLift (rest 49 39 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_39_2 : rest 49 39 33 = true := vizMemCalc_run_49_39_2.down
theorem row_49_39 : Rows 49 39 40 := single (bind run_49_39_0 (bind run_49_39_1 run_49_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_14_0 : PLift (rest 50 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_14_0 : rest 50 14 0 = true := vizMemCalc_run_50_14_0.down
theorem row_50_14 : Rows 50 14 15 := single run_50_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_36_0 : PLift (cut 50 36 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_36_0 : cut 50 36 0 6 = true := vizMemCalc_run_50_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_36_1 : PLift (cut 50 36 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_36_1 : cut 50 36 6 4 = true := vizMemCalc_run_50_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_36_2 : PLift (cut 50 36 10 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_36_2 : cut 50 36 10 14 = true := vizMemCalc_run_50_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_36_3 : PLift (cut 50 36 24 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_36_3 : cut 50 36 24 11 = true := vizMemCalc_run_50_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_36_4 : PLift (cut 50 36 35 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_36_4 : cut 50 36 35 8 = true := vizMemCalc_run_50_36_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_36_5 : PLift (rest 50 36 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_36_5 : rest 50 36 43 = true := vizMemCalc_run_50_36_5.down
theorem row_50_36 : Rows 50 36 37 := single (bind run_50_36_0 (bind run_50_36_1 (bind run_50_36_2 (bind run_50_36_3 (bind run_50_36_4 run_50_36_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_39_0 : PLift (cut 50 39 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_39_0 : cut 50 39 0 16 = true := vizMemCalc_run_50_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_39_1 : PLift (cut 50 39 16 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_39_1 : cut 50 39 16 17 = true := vizMemCalc_run_50_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_39_2 : PLift (rest 50 39 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_39_2 : rest 50 39 33 = true := vizMemCalc_run_50_39_2.down
theorem row_50_39 : Rows 50 39 40 := single (bind run_50_39_0 (bind run_50_39_1 run_50_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_57_0 : PLift (cut 50 57 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_57_0 : cut 50 57 0 24 = true := vizMemCalc_run_50_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_57_1 : PLift (cut 50 57 24 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_57_1 : cut 50 57 24 9 = true := vizMemCalc_run_50_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_57_2 : PLift (rest 50 57 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_57_2 : rest 50 57 33 = true := vizMemCalc_run_50_57_2.down
theorem row_50_57 : Rows 50 57 58 := single (bind run_50_57_0 (bind run_50_57_1 run_50_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_64_0 : PLift (rest 51 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_64_0 : rest 51 64 0 = true := vizMemCalc_run_51_64_0.down
theorem row_51_64 : Rows 51 64 65 := single run_51_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_1_0 : PLift (rest 52 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_1_0 : rest 52 1 0 = true := vizMemCalc_run_52_1_0.down
theorem row_52_1 : Rows 52 1 2 := single run_52_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_37_0 : PLift (cut 52 37 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_37_0 : cut 52 37 0 19 = true := vizMemCalc_run_52_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_37_1 : PLift (cut 52 37 19 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_37_1 : cut 52 37 19 25 = true := vizMemCalc_run_52_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_37_2 : PLift (rest 52 37 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_37_2 : rest 52 37 44 = true := vizMemCalc_run_52_37_2.down
theorem row_52_37 : Rows 52 37 38 := single (bind run_52_37_0 (bind run_52_37_1 run_52_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_89_0 : PLift (cut 52 89 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_89_0 : cut 52 89 0 16 = true := vizMemCalc_run_52_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_89_1 : PLift (cut 52 89 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_89_1 : cut 52 89 16 5 = true := vizMemCalc_run_52_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_89_2 : PLift (rest 52 89 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_89_2 : rest 52 89 21 = true := vizMemCalc_run_52_89_2.down
theorem row_52_89 : Rows 52 89 90 := single (bind run_52_89_0 (bind run_52_89_1 run_52_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_22_0 : PLift (cut 54 22 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_22_0 : cut 54 22 0 31 = true := vizMemCalc_run_54_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_22_1 : PLift (rest 54 22 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_22_1 : rest 54 22 31 = true := vizMemCalc_run_54_22_1.down
theorem row_54_22 : Rows 54 22 23 := single (bind run_54_22_0 run_54_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_98_0 : PLift (rest 54 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_98_0 : rest 54 98 0 = true := vizMemCalc_run_54_98_0.down
theorem row_54_98 : Rows 54 98 99 := single run_54_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_39_0 : PLift (cut 55 39 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_39_0 : cut 55 39 0 23 = true := vizMemCalc_run_55_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_39_1 : PLift (rest 55 39 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_39_1 : rest 55 39 23 = true := vizMemCalc_run_55_39_1.down
theorem row_55_39 : Rows 55 39 40 := single (bind run_55_39_0 run_55_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_41_0 : PLift (rest 55 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_41_0 : rest 55 41 0 = true := vizMemCalc_run_55_41_0.down
theorem row_55_41 : Rows 55 41 42 := single run_55_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_17_0 : PLift (cut 58 17 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_17_0 : cut 58 17 0 23 = true := vizMemCalc_run_58_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_17_1 : PLift (rest 58 17 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_17_1 : rest 58 17 23 = true := vizMemCalc_run_58_17_1.down
theorem row_58_17 : Rows 58 17 18 := single (bind run_58_17_0 run_58_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_15_0 : PLift (rest 59 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_15_0 : rest 59 15 0 = true := vizMemCalc_run_59_15_0.down
theorem row_59_15 : Rows 59 15 16 := single run_59_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_100_0 : PLift (rest 59 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_100_0 : rest 59 100 0 = true := vizMemCalc_run_59_100_0.down
theorem row_59_100 : Rows 59 100 101 := single run_59_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_29 : PLift (many 62 29 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_29 : many 62 29 3 = true := vizMemCalc_run_62_29.down
theorem row_62_29 : Rows 62 29 32 := block run_62_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_3_0 : PLift (rest 63 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_3_0 : rest 63 3 0 = true := vizMemCalc_run_63_3_0.down
theorem row_63_3 : Rows 63 3 4 := single run_63_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_36_0 : PLift (cut 63 36 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_36_0 : cut 63 36 0 10 = true := vizMemCalc_run_63_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_36_1 : PLift (rest 63 36 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_36_1 : rest 63 36 10 = true := vizMemCalc_run_63_36_1.down
theorem row_63_36 : Rows 63 36 37 := single (bind run_63_36_0 run_63_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_30_0 : PLift (cut 67 30 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_30_0 : cut 67 30 0 7 = true := vizMemCalc_run_67_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_30_1 : PLift (rest 67 30 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_30_1 : rest 67 30 7 = true := vizMemCalc_run_67_30_1.down
theorem row_67_30 : Rows 67 30 31 := single (bind run_67_30_0 run_67_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_31_0 : PLift (rest 67 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_31_0 : rest 67 31 0 = true := vizMemCalc_run_67_31_0.down
theorem row_67_31 : Rows 67 31 32 := single run_67_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_78_0 : PLift (cut 70 78 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_78_0 : cut 70 78 0 5 = true := vizMemCalc_run_70_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_78_1 : PLift (cut 70 78 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_78_1 : cut 70 78 5 5 = true := vizMemCalc_run_70_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_78_2 : PLift (cut 70 78 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_78_2 : cut 70 78 10 10 = true := vizMemCalc_run_70_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_78_3 : PLift (cut 70 78 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_78_3 : cut 70 78 20 1 = true := vizMemCalc_run_70_78_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_78_4 : PLift (rest 70 78 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_78_4 : rest 70 78 21 = true := vizMemCalc_run_70_78_4.down
theorem row_70_78 : Rows 70 78 79 := single (bind run_70_78_0 (bind run_70_78_1 (bind run_70_78_2 (bind run_70_78_3 run_70_78_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_45_0 : PLift (cut 71 45 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_45_0 : cut 71 45 0 11 = true := vizMemCalc_run_71_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_45_1 : PLift (cut 71 45 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_45_1 : cut 71 45 11 6 = true := vizMemCalc_run_71_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_45_2 : PLift (cut 71 45 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_45_2 : cut 71 45 17 5 = true := vizMemCalc_run_71_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_45_3 : PLift (cut 71 45 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_45_3 : cut 71 45 22 4 = true := vizMemCalc_run_71_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_45_4 : PLift (rest 71 45 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_45_4 : rest 71 45 26 = true := vizMemCalc_run_71_45_4.down
theorem row_71_45 : Rows 71 45 46 := single (bind run_71_45_0 (bind run_71_45_1 (bind run_71_45_2 (bind run_71_45_3 run_71_45_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_18_0 : PLift (cut 72 18 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_18_0 : cut 72 18 0 4 = true := vizMemCalc_run_72_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_18_1 : PLift (cut 72 18 4 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_18_1 : cut 72 18 4 19 = true := vizMemCalc_run_72_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_18_2 : PLift (rest 72 18 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_18_2 : rest 72 18 23 = true := vizMemCalc_run_72_18_2.down
theorem row_72_18 : Rows 72 18 19 := single (bind run_72_18_0 (bind run_72_18_1 run_72_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_108_0 : PLift (rest 74 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_108_0 : rest 74 108 0 = true := vizMemCalc_run_74_108_0.down
theorem row_74_108 : Rows 74 108 109 := single run_74_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_131_0 : PLift (cut 74 131 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_131_0 : cut 74 131 0 4 = true := vizMemCalc_run_74_131_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_131_1 : PLift (cut 74 131 4 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_131_1 : cut 74 131 4 9 = true := vizMemCalc_run_74_131_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_131_2 : PLift (rest 74 131 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_131_2 : rest 74 131 13 = true := vizMemCalc_run_74_131_2.down
theorem row_74_131 : Rows 74 131 132 := single (bind run_74_131_0 (bind run_74_131_1 run_74_131_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_69_0 : PLift (rest 75 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_69_0 : rest 75 69 0 = true := vizMemCalc_run_75_69_0.down
theorem row_75_69 : Rows 75 69 70 := single run_75_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_12_0 : PLift (cut 76 12 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_12_0 : cut 76 12 0 7 = true := vizMemCalc_run_76_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_12_1 : PLift (cut 76 12 7 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_12_1 : cut 76 12 7 17 = true := vizMemCalc_run_76_12_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_12_2 : PLift (rest 76 12 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_12_2 : rest 76 12 24 = true := vizMemCalc_run_76_12_2.down
theorem row_76_12 : Rows 76 12 13 := single (bind run_76_12_0 (bind run_76_12_1 run_76_12_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_23_0 : PLift (cut 79 23 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_23_0 : cut 79 23 0 15 = true := vizMemCalc_run_79_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_23_1 : PLift (rest 79 23 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_23_1 : rest 79 23 15 = true := vizMemCalc_run_79_23_1.down
theorem row_79_23 : Rows 79 23 24 := single (bind run_79_23_0 run_79_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_56_0 : PLift (cut 80 56 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_56_0 : cut 80 56 0 36 = true := vizMemCalc_run_80_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_56_1 : PLift (rest 80 56 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_56_1 : rest 80 56 36 = true := vizMemCalc_run_80_56_1.down
theorem row_80_56 : Rows 80 56 57 := single (bind run_80_56_0 run_80_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_113_0 : PLift (cut 82 113 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_113_0 : cut 82 113 0 6 = true := vizMemCalc_run_82_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_113_1 : PLift (cut 82 113 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_113_1 : cut 82 113 6 3 = true := vizMemCalc_run_82_113_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_113_2 : PLift (rest 82 113 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_113_2 : rest 82 113 9 = true := vizMemCalc_run_82_113_2.down
theorem row_82_113 : Rows 82 113 114 := single (bind run_82_113_0 (bind run_82_113_1 run_82_113_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_23_0 : PLift (rest 84 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_23_0 : rest 84 23 0 = true := vizMemCalc_run_84_23_0.down
theorem row_84_23 : Rows 84 23 24 := single run_84_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_40_0 : PLift (cut 84 40 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_40_0 : cut 84 40 0 22 = true := vizMemCalc_run_84_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_40_1 : PLift (cut 84 40 22 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_40_1 : cut 84 40 22 7 = true := vizMemCalc_run_84_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_40_2 : PLift (cut 84 40 29 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_40_2 : cut 84 40 29 5 = true := vizMemCalc_run_84_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_40_3 : PLift (rest 84 40 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_40_3 : rest 84 40 34 = true := vizMemCalc_run_84_40_3.down
theorem row_84_40 : Rows 84 40 41 := single (bind run_84_40_0 (bind run_84_40_1 (bind run_84_40_2 run_84_40_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_62_0 : PLift (cut 84 62 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_62_0 : cut 84 62 0 20 = true := vizMemCalc_run_84_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_62_1 : PLift (cut 84 62 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_62_1 : cut 84 62 20 7 = true := vizMemCalc_run_84_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_62_2 : PLift (cut 84 62 27 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_62_2 : cut 84 62 27 10 = true := vizMemCalc_run_84_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_62_3 : PLift (cut 84 62 37 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_62_3 : cut 84 62 37 5 = true := vizMemCalc_run_84_62_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_62_4 : PLift (rest 84 62 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_62_4 : rest 84 62 42 = true := vizMemCalc_run_84_62_4.down
theorem row_84_62 : Rows 84 62 63 := single (bind run_84_62_0 (bind run_84_62_1 (bind run_84_62_2 (bind run_84_62_3 run_84_62_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_45 : PLift (many 85 45 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_85_45 : many 85 45 11 = true := vizMemCalc_run_85_45.down
theorem row_85_45 : Rows 85 45 56 := block run_85_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_15_0 : PLift (rest 87 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_15_0 : rest 87 15 0 = true := vizMemCalc_run_87_15_0.down
theorem row_87_15 : Rows 87 15 16 := single run_87_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_9_0 : PLift (rest 89 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_9_0 : rest 89 9 0 = true := vizMemCalc_run_89_9_0.down
theorem row_89_9 : Rows 89 9 10 := single run_89_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_33_0 : PLift (cut 89 33 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_33_0 : cut 89 33 0 20 = true := vizMemCalc_run_89_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_33_1 : PLift (rest 89 33 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_33_1 : rest 89 33 20 = true := vizMemCalc_run_89_33_1.down
theorem row_89_33 : Rows 89 33 34 := single (bind run_89_33_0 run_89_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_62_0 : PLift (cut 90 62 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_62_0 : cut 90 62 0 11 = true := vizMemCalc_run_90_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_62_1 : PLift (cut 90 62 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_62_1 : cut 90 62 11 9 = true := vizMemCalc_run_90_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_62_2 : PLift (cut 90 62 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_62_2 : cut 90 62 20 10 = true := vizMemCalc_run_90_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_62_3 : PLift (cut 90 62 30 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_62_3 : cut 90 62 30 6 = true := vizMemCalc_run_90_62_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_62_4 : PLift (cut 90 62 36 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_62_4 : cut 90 62 36 5 = true := vizMemCalc_run_90_62_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_62_5 : PLift (cut 90 62 41 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_62_5 : cut 90 62 41 8 = true := vizMemCalc_run_90_62_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_62_6 : PLift (rest 90 62 49 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_62_6 : rest 90 62 49 = true := vizMemCalc_run_90_62_6.down
theorem row_90_62 : Rows 90 62 63 := single (bind run_90_62_0 (bind run_90_62_1 (bind run_90_62_2 (bind run_90_62_3 (bind run_90_62_4 (bind run_90_62_5 run_90_62_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_107 : PLift (many 90 107 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_90_107 : many 90 107 2 = true := vizMemCalc_run_90_107.down
theorem row_90_107 : Rows 90 107 109 := block run_90_107

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_109_0 : PLift (cut 90 109 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_109_0 : cut 90 109 0 6 = true := vizMemCalc_run_90_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_109_1 : PLift (cut 90 109 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_109_1 : cut 90 109 6 2 = true := vizMemCalc_run_90_109_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_109_2 : PLift (rest 90 109 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_109_2 : rest 90 109 8 = true := vizMemCalc_run_90_109_2.down
theorem row_90_109 : Rows 90 109 110 := single (bind run_90_109_0 (bind run_90_109_1 run_90_109_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_105_0 : PLift (cut 97 105 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_105_0 : cut 97 105 0 9 = true := vizMemCalc_run_97_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_105_1 : PLift (rest 97 105 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_105_1 : rest 97 105 9 = true := vizMemCalc_run_97_105_1.down
theorem row_97_105 : Rows 97 105 106 := single (bind run_97_105_0 run_97_105_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_81_0 : PLift (cut 98 81 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_81_0 : cut 98 81 0 11 = true := vizMemCalc_run_98_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_81_1 : PLift (rest 98 81 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_81_1 : rest 98 81 11 = true := vizMemCalc_run_98_81_1.down
theorem row_98_81 : Rows 98 81 82 := single (bind run_98_81_0 run_98_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_91_0 : PLift (cut 98 91 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_91_0 : cut 98 91 0 6 = true := vizMemCalc_run_98_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_91_1 : PLift (cut 98 91 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_91_1 : cut 98 91 6 1 = true := vizMemCalc_run_98_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_91_2 : PLift (cut 98 91 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_91_2 : cut 98 91 7 3 = true := vizMemCalc_run_98_91_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_91_3 : PLift (cut 98 91 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_91_3 : cut 98 91 10 4 = true := vizMemCalc_run_98_91_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_91_4 : PLift (cut 98 91 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_91_4 : cut 98 91 14 1 = true := vizMemCalc_run_98_91_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_91_5 : PLift (cut 98 91 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_91_5 : cut 98 91 15 6 = true := vizMemCalc_run_98_91_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_91_6 : PLift (rest 98 91 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_91_6 : rest 98 91 21 = true := vizMemCalc_run_98_91_6.down
theorem row_98_91 : Rows 98 91 92 := single (bind run_98_91_0 (bind run_98_91_1 (bind run_98_91_2 (bind run_98_91_3 (bind run_98_91_4 (bind run_98_91_5 run_98_91_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_115_0 : PLift (cut 98 115 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_115_0 : cut 98 115 0 7 = true := vizMemCalc_run_98_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_115_1 : PLift (rest 98 115 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_115_1 : rest 98 115 7 = true := vizMemCalc_run_98_115_1.down
theorem row_98_115 : Rows 98 115 116 := single (bind run_98_115_0 run_98_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_33_0 : PLift (rest 100 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_33_0 : rest 100 33 0 = true := vizMemCalc_run_100_33_0.down
theorem row_100_33 : Rows 100 33 34 := single run_100_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_3_0 : PLift (cut 102 3 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_3_0 : cut 102 3 0 19 = true := vizMemCalc_run_102_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_3_1 : PLift (rest 102 3 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_3_1 : rest 102 3 19 = true := vizMemCalc_run_102_3_1.down
theorem row_102_3 : Rows 102 3 4 := single (bind run_102_3_0 run_102_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_39_0 : PLift (cut 102 39 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_39_0 : cut 102 39 0 7 = true := vizMemCalc_run_102_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_39_1 : PLift (cut 102 39 7 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_39_1 : cut 102 39 7 11 = true := vizMemCalc_run_102_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_39_2 : PLift (cut 102 39 18 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_39_2 : cut 102 39 18 17 = true := vizMemCalc_run_102_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_39_3 : PLift (rest 102 39 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_39_3 : rest 102 39 35 = true := vizMemCalc_run_102_39_3.down
theorem row_102_39 : Rows 102 39 40 := single (bind run_102_39_0 (bind run_102_39_1 (bind run_102_39_2 run_102_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_120_0 : PLift (cut 102 120 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_120_0 : cut 102 120 0 12 = true := vizMemCalc_run_102_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_120_1 : PLift (rest 102 120 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_120_1 : rest 102 120 12 = true := vizMemCalc_run_102_120_1.down
theorem row_102_120 : Rows 102 120 121 := single (bind run_102_120_0 run_102_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_11_0 : PLift (rest 104 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_11_0 : rest 104 11 0 = true := vizMemCalc_run_104_11_0.down
theorem row_104_11 : Rows 104 11 12 := single run_104_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_86_0 : PLift (rest 105 86 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_86_0 : rest 105 86 0 = true := vizMemCalc_run_105_86_0.down
theorem row_105_86 : Rows 105 86 87 := single run_105_86_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_4_0 : PLift (rest 110 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_110_4_0 : rest 110 4 0 = true := vizMemCalc_run_110_4_0.down
theorem row_110_4 : Rows 110 4 5 := single run_110_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_13_0 : PLift (cut 118 13 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_13_0 : cut 118 13 0 10 = true := vizMemCalc_run_118_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_13_1 : PLift (cut 118 13 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_13_1 : cut 118 13 10 12 = true := vizMemCalc_run_118_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_13_2 : PLift (rest 118 13 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_13_2 : rest 118 13 22 = true := vizMemCalc_run_118_13_2.down
theorem row_118_13 : Rows 118 13 14 := single (bind run_118_13_0 (bind run_118_13_1 run_118_13_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_88_0 : PLift (cut 118 88 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_88_0 : cut 118 88 0 5 = true := vizMemCalc_run_118_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_88_1 : PLift (cut 118 88 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_88_1 : cut 118 88 5 3 = true := vizMemCalc_run_118_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_88_2 : PLift (cut 118 88 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_88_2 : cut 118 88 8 6 = true := vizMemCalc_run_118_88_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_88_3 : PLift (rest 118 88 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_88_3 : rest 118 88 14 = true := vizMemCalc_run_118_88_3.down
theorem row_118_88 : Rows 118 88 89 := single (bind run_118_88_0 (bind run_118_88_1 (bind run_118_88_2 run_118_88_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_24_0 : PLift (cut 119 24 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_24_0 : cut 119 24 0 17 = true := vizMemCalc_run_119_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_24_1 : PLift (cut 119 24 17 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_24_1 : cut 119 24 17 22 = true := vizMemCalc_run_119_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_24_2 : PLift (rest 119 24 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_24_2 : rest 119 24 39 = true := vizMemCalc_run_119_24_2.down
theorem row_119_24 : Rows 119 24 25 := single (bind run_119_24_0 (bind run_119_24_1 run_119_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_42_0 : PLift (cut 119 42 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_42_0 : cut 119 42 0 33 = true := vizMemCalc_run_119_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_42_1 : PLift (rest 119 42 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_42_1 : rest 119 42 33 = true := vizMemCalc_run_119_42_1.down
theorem row_119_42 : Rows 119 42 43 := single (bind run_119_42_0 run_119_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_64_0 : PLift (rest 119 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_64_0 : rest 119 64 0 = true := vizMemCalc_run_119_64_0.down
theorem row_119_64 : Rows 119 64 65 := single run_119_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_116_0 : PLift (cut 119 116 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_116_0 : cut 119 116 0 11 = true := vizMemCalc_run_119_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_116_1 : PLift (rest 119 116 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_116_1 : rest 119 116 11 = true := vizMemCalc_run_119_116_1.down
theorem row_119_116 : Rows 119 116 117 := single (bind run_119_116_0 run_119_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_5_0 : PLift (cut 121 5 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_5_0 : cut 121 5 0 4 = true := vizMemCalc_run_121_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_5_1 : PLift (rest 121 5 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_5_1 : rest 121 5 4 = true := vizMemCalc_run_121_5_1.down
theorem row_121_5 : Rows 121 5 6 := single (bind run_121_5_0 run_121_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_73 : PLift (many 122 73 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_73 : many 122 73 2 = true := vizMemCalc_run_122_73.down
theorem row_122_73 : Rows 122 73 75 := block run_122_73

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_26_0 : PLift (cut 123 26 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_26_0 : cut 123 26 0 5 = true := vizMemCalc_run_123_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_26_1 : PLift (rest 123 26 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_26_1 : rest 123 26 5 = true := vizMemCalc_run_123_26_1.down
theorem row_123_26 : Rows 123 26 27 := single (bind run_123_26_0 run_123_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_33_0 : PLift (rest 124 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_33_0 : rest 124 33 0 = true := vizMemCalc_run_124_33_0.down
theorem row_124_33 : Rows 124 33 34 := single run_124_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_54_0 : PLift (cut 126 54 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_54_0 : cut 126 54 0 6 = true := vizMemCalc_run_126_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_54_1 : PLift (rest 126 54 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_54_1 : rest 126 54 6 = true := vizMemCalc_run_126_54_1.down
theorem row_126_54 : Rows 126 54 55 := single (bind run_126_54_0 run_126_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_99_0 : PLift (rest 127 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_99_0 : rest 127 99 0 = true := vizMemCalc_run_127_99_0.down
theorem row_127_99 : Rows 127 99 100 := single run_127_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_58_0 : PLift (cut 128 58 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_58_0 : cut 128 58 0 2 = true := vizMemCalc_run_128_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_58_1 : PLift (rest 128 58 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_58_1 : rest 128 58 2 = true := vizMemCalc_run_128_58_1.down
theorem row_128_58 : Rows 128 58 59 := single (bind run_128_58_0 run_128_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_0_0 : PLift (cut 129 0 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_0_0 : cut 129 0 0 22 = true := vizMemCalc_run_129_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_0_1 : PLift (rest 129 0 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_0_1 : rest 129 0 22 = true := vizMemCalc_run_129_0_1.down
theorem row_129_0 : Rows 129 0 1 := single (bind run_129_0_0 run_129_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_35_0 : PLift (cut 129 35 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_35_0 : cut 129 35 0 21 = true := vizMemCalc_run_129_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_35_1 : PLift (cut 129 35 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_35_1 : cut 129 35 21 8 = true := vizMemCalc_run_129_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_35_2 : PLift (rest 129 35 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_35_2 : rest 129 35 29 = true := vizMemCalc_run_129_35_2.down
theorem row_129_35 : Rows 129 35 36 := single (bind run_129_35_0 (bind run_129_35_1 run_129_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_41_0 : PLift (cut 129 41 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_41_0 : cut 129 41 0 8 = true := vizMemCalc_run_129_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_41_1 : PLift (cut 129 41 8 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_41_1 : cut 129 41 8 12 = true := vizMemCalc_run_129_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_41_2 : PLift (cut 129 41 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_41_2 : cut 129 41 20 12 = true := vizMemCalc_run_129_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_41_3 : PLift (rest 129 41 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_41_3 : rest 129 41 32 = true := vizMemCalc_run_129_41_3.down
theorem row_129_41 : Rows 129 41 42 := single (bind run_129_41_0 (bind run_129_41_1 (bind run_129_41_2 run_129_41_3)))


end KTen.SupportBatch
