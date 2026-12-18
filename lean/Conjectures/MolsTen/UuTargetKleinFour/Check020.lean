import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_14_0 : PLift (cut 26 14 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_14_0 : cut 26 14 0 16 = true := vizMemCalc_run_26_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_14_1 : PLift (cut 26 14 16 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_14_1 : cut 26 14 16 8 = true := vizMemCalc_run_26_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_14_2 : PLift (cut 26 14 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_14_2 : cut 26 14 24 6 = true := vizMemCalc_run_26_14_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_14_3 : PLift (rest 26 14 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_14_3 : rest 26 14 30 = true := vizMemCalc_run_26_14_3.down
theorem row_26_14 : Rows 26 14 15 := single (bind run_26_14_0 (bind run_26_14_1 (bind run_26_14_2 run_26_14_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_0_0 : PLift (cut 27 0 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_0_0 : cut 27 0 0 11 = true := vizMemCalc_run_27_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_0_1 : PLift (rest 27 0 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_0_1 : rest 27 0 11 = true := vizMemCalc_run_27_0_1.down
theorem row_27_0 : Rows 27 0 1 := single (bind run_27_0_0 run_27_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_7 : PLift (many 28 7 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_7 : many 28 7 2 = true := vizMemCalc_run_28_7.down
theorem row_28_7 : Rows 28 7 9 := block run_28_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_0_0 : PLift (rest 38 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_0_0 : rest 38 0 0 = true := vizMemCalc_run_38_0_0.down
theorem row_38_0 : Rows 38 0 1 := single run_38_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_65_0 : PLift (rest 45 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_65_0 : rest 45 65 0 = true := vizMemCalc_run_45_65_0.down
theorem row_45_65 : Rows 45 65 66 := single run_45_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_9 : PLift (many 46 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_9 : many 46 9 2 = true := vizMemCalc_run_46_9.down
theorem row_46_9 : Rows 46 9 11 := block run_46_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_105_0 : PLift (rest 46 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_105_0 : rest 46 105 0 = true := vizMemCalc_run_46_105_0.down
theorem row_46_105 : Rows 46 105 106 := single run_46_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_48_0 : PLift (cut 47 48 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_48_0 : cut 47 48 0 28 = true := vizMemCalc_run_47_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_48_1 : PLift (rest 47 48 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_48_1 : rest 47 48 28 = true := vizMemCalc_run_47_48_1.down
theorem row_47_48 : Rows 47 48 49 := single (bind run_47_48_0 run_47_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_59_0 : PLift (cut 47 59 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_59_0 : cut 47 59 0 31 = true := vizMemCalc_run_47_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_59_1 : PLift (rest 47 59 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_59_1 : rest 47 59 31 = true := vizMemCalc_run_47_59_1.down
theorem row_47_59 : Rows 47 59 60 := single (bind run_47_59_0 run_47_59_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_1_0 : PLift (rest 49 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_1_0 : rest 49 1 0 = true := vizMemCalc_run_49_1_0.down
theorem row_49_1 : Rows 49 1 2 := single run_49_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_54_0 : PLift (cut 49 54 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_54_0 : cut 49 54 0 28 = true := vizMemCalc_run_49_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_54_1 : PLift (rest 49 54 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_54_1 : rest 49 54 28 = true := vizMemCalc_run_49_54_1.down
theorem row_49_54 : Rows 49 54 55 := single (bind run_49_54_0 run_49_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_108 : PLift (many 49 108 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_49_108 : many 49 108 2 = true := vizMemCalc_run_49_108.down
theorem row_49_108 : Rows 49 108 110 := block run_49_108

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_122 : PLift (many 49 122 22 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_49_122 : many 49 122 22 = true := vizMemCalc_run_49_122.down
theorem row_49_122 : Rows 49 122 144 := block run_49_122

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_10_0 : PLift (cut 50 10 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_10_0 : cut 50 10 0 25 = true := vizMemCalc_run_50_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_10_1 : PLift (rest 50 10 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_10_1 : rest 50 10 25 = true := vizMemCalc_run_50_10_1.down
theorem row_50_10 : Rows 50 10 11 := single (bind run_50_10_0 run_50_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_30_0 : PLift (cut 50 30 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_30_0 : cut 50 30 0 22 = true := vizMemCalc_run_50_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_30_1 : PLift (cut 50 30 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_30_1 : cut 50 30 22 4 = true := vizMemCalc_run_50_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_30_2 : PLift (rest 50 30 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_30_2 : rest 50 30 26 = true := vizMemCalc_run_50_30_2.down
theorem row_50_30 : Rows 50 30 31 := single (bind run_50_30_0 (bind run_50_30_1 run_50_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_51_0 : PLift (cut 50 51 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_51_0 : cut 50 51 0 28 = true := vizMemCalc_run_50_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_51_1 : PLift (cut 50 51 28 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_51_1 : cut 50 51 28 13 = true := vizMemCalc_run_50_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_51_2 : PLift (rest 50 51 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_51_2 : rest 50 51 41 = true := vizMemCalc_run_50_51_2.down
theorem row_50_51 : Rows 50 51 52 := single (bind run_50_51_0 (bind run_50_51_1 run_50_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_113_0 : PLift (cut 50 113 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_113_0 : cut 50 113 0 6 = true := vizMemCalc_run_50_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_113_1 : PLift (rest 50 113 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_113_1 : rest 50 113 6 = true := vizMemCalc_run_50_113_1.down
theorem row_50_113 : Rows 50 113 114 := single (bind run_50_113_0 run_50_113_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_63_0 : PLift (cut 51 63 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_63_0 : cut 51 63 0 10 = true := vizMemCalc_run_51_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_63_1 : PLift (rest 51 63 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_63_1 : rest 51 63 10 = true := vizMemCalc_run_51_63_1.down
theorem row_51_63 : Rows 51 63 64 := single (bind run_51_63_0 run_51_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_43_0 : PLift (cut 52 43 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_43_0 : cut 52 43 0 23 = true := vizMemCalc_run_52_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_43_1 : PLift (cut 52 43 23 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_43_1 : cut 52 43 23 12 = true := vizMemCalc_run_52_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_43_2 : PLift (rest 52 43 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_43_2 : rest 52 43 35 = true := vizMemCalc_run_52_43_2.down
theorem row_52_43 : Rows 52 43 44 := single (bind run_52_43_0 (bind run_52_43_1 run_52_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_47_0 : PLift (cut 52 47 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_47_0 : cut 52 47 0 17 = true := vizMemCalc_run_52_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_47_1 : PLift (cut 52 47 17 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_47_1 : cut 52 47 17 19 = true := vizMemCalc_run_52_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_47_2 : PLift (rest 52 47 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_47_2 : rest 52 47 36 = true := vizMemCalc_run_52_47_2.down
theorem row_52_47 : Rows 52 47 48 := single (bind run_52_47_0 (bind run_52_47_1 run_52_47_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_0 : PLift (cut 52 48 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_0 : cut 52 48 0 5 = true := vizMemCalc_run_52_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_1 : PLift (cut 52 48 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_1 : cut 52 48 5 1 = true := vizMemCalc_run_52_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_2 : PLift (cut 52 48 6 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_2 : cut 52 48 6 8 = true := vizMemCalc_run_52_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_3 : PLift (cut 52 48 14 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_3 : cut 52 48 14 12 = true := vizMemCalc_run_52_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_4 : PLift (cut 52 48 26 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_4 : cut 52 48 26 9 = true := vizMemCalc_run_52_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_5 : PLift (cut 52 48 35 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_5 : cut 52 48 35 5 = true := vizMemCalc_run_52_48_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_6 : PLift (cut 52 48 40 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_6 : cut 52 48 40 1 = true := vizMemCalc_run_52_48_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_7 : PLift (cut 52 48 41 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_48_7 : cut 52 48 41 1 = true := vizMemCalc_run_52_48_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_48_8 : PLift (rest 52 48 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_48_8 : rest 52 48 42 = true := vizMemCalc_run_52_48_8.down
theorem row_52_48 : Rows 52 48 49 := single (bind run_52_48_0 (bind run_52_48_1 (bind run_52_48_2 (bind run_52_48_3 (bind run_52_48_4 (bind run_52_48_5 (bind run_52_48_6 (bind run_52_48_7 run_52_48_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_38_0 : PLift (rest 54 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_38_0 : rest 54 38 0 = true := vizMemCalc_run_54_38_0.down
theorem row_54_38 : Rows 54 38 39 := single run_54_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_56_0 : PLift (cut 55 56 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_56_0 : cut 55 56 0 20 = true := vizMemCalc_run_55_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_56_1 : PLift (cut 55 56 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_56_1 : cut 55 56 20 6 = true := vizMemCalc_run_55_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_56_2 : PLift (cut 55 56 26 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_56_2 : cut 55 56 26 2 = true := vizMemCalc_run_55_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_56_3 : PLift (rest 55 56 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_56_3 : rest 55 56 28 = true := vizMemCalc_run_55_56_3.down
theorem row_55_56 : Rows 55 56 57 := single (bind run_55_56_0 (bind run_55_56_1 (bind run_55_56_2 run_55_56_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_14_0 : PLift (cut 58 14 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_14_0 : cut 58 14 0 8 = true := vizMemCalc_run_58_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_14_1 : PLift (cut 58 14 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_14_1 : cut 58 14 8 3 = true := vizMemCalc_run_58_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_14_2 : PLift (rest 58 14 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_14_2 : rest 58 14 11 = true := vizMemCalc_run_58_14_2.down
theorem row_58_14 : Rows 58 14 15 := single (bind run_58_14_0 (bind run_58_14_1 run_58_14_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_57_0 : PLift (cut 58 57 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_57_0 : cut 58 57 0 11 = true := vizMemCalc_run_58_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_57_1 : PLift (cut 58 57 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_57_1 : cut 58 57 11 6 = true := vizMemCalc_run_58_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_57_2 : PLift (cut 58 57 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_57_2 : cut 58 57 17 2 = true := vizMemCalc_run_58_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_57_3 : PLift (cut 58 57 19 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_57_3 : cut 58 57 19 14 = true := vizMemCalc_run_58_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_57_4 : PLift (rest 58 57 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_57_4 : rest 58 57 33 = true := vizMemCalc_run_58_57_4.down
theorem row_58_57 : Rows 58 57 58 := single (bind run_58_57_0 (bind run_58_57_1 (bind run_58_57_2 (bind run_58_57_3 run_58_57_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_71_0 : PLift (rest 58 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_71_0 : rest 58 71 0 = true := vizMemCalc_run_58_71_0.down
theorem row_58_71 : Rows 58 71 72 := single run_58_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_100_0 : PLift (rest 58 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_100_0 : rest 58 100 0 = true := vizMemCalc_run_58_100_0.down
theorem row_58_100 : Rows 58 100 101 := single run_58_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_88_0 : PLift (cut 59 88 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_88_0 : cut 59 88 0 9 = true := vizMemCalc_run_59_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_88_1 : PLift (cut 59 88 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_88_1 : cut 59 88 9 3 = true := vizMemCalc_run_59_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_88_2 : PLift (cut 59 88 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_88_2 : cut 59 88 12 5 = true := vizMemCalc_run_59_88_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_88_3 : PLift (cut 59 88 17 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_88_3 : cut 59 88 17 13 = true := vizMemCalc_run_59_88_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_88_4 : PLift (rest 59 88 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_88_4 : rest 59 88 30 = true := vizMemCalc_run_59_88_4.down
theorem row_59_88 : Rows 59 88 89 := single (bind run_59_88_0 (bind run_59_88_1 (bind run_59_88_2 (bind run_59_88_3 run_59_88_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_16 : PLift (many 60 16 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_16 : many 60 16 8 = true := vizMemCalc_run_60_16.down
theorem row_60_16 : Rows 60 16 24 := block run_60_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_29 : PLift (many 60 29 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_29 : many 60 29 8 = true := vizMemCalc_run_60_29.down
theorem row_60_29 : Rows 60 29 37 := block run_60_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_29 : PLift (many 63 29 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_29 : many 63 29 2 = true := vizMemCalc_run_63_29.down
theorem row_63_29 : Rows 63 29 31 := block run_63_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_62_0 : PLift (cut 67 62 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_62_0 : cut 67 62 0 1 = true := vizMemCalc_run_67_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_62_1 : PLift (rest 67 62 1 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_62_1 : rest 67 62 1 = true := vizMemCalc_run_67_62_1.down
theorem row_67_62 : Rows 67 62 63 := single (bind run_67_62_0 run_67_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_16_0 : PLift (rest 68 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_16_0 : rest 68 16 0 = true := vizMemCalc_run_68_16_0.down
theorem row_68_16 : Rows 68 16 17 := single run_68_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_29_0 : PLift (rest 69 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_29_0 : rest 69 29 0 = true := vizMemCalc_run_69_29_0.down
theorem row_69_29 : Rows 69 29 30 := single run_69_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_27_0 : PLift (rest 71 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_27_0 : rest 71 27 0 = true := vizMemCalc_run_71_27_0.down
theorem row_71_27 : Rows 71 27 28 := single run_71_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_39_0 : PLift (cut 72 39 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_39_0 : cut 72 39 0 20 = true := vizMemCalc_run_72_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_39_1 : PLift (cut 72 39 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_39_1 : cut 72 39 20 6 = true := vizMemCalc_run_72_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_39_2 : PLift (cut 72 39 26 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_39_2 : cut 72 39 26 8 = true := vizMemCalc_run_72_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_39_3 : PLift (rest 72 39 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_39_3 : rest 72 39 34 = true := vizMemCalc_run_72_39_3.down
theorem row_72_39 : Rows 72 39 40 := single (bind run_72_39_0 (bind run_72_39_1 (bind run_72_39_2 run_72_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_40_0 : PLift (cut 72 40 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_40_0 : cut 72 40 0 20 = true := vizMemCalc_run_72_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_40_1 : PLift (cut 72 40 20 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_40_1 : cut 72 40 20 8 = true := vizMemCalc_run_72_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_40_2 : PLift (cut 72 40 28 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_40_2 : cut 72 40 28 14 = true := vizMemCalc_run_72_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_40_3 : PLift (rest 72 40 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_40_3 : rest 72 40 42 = true := vizMemCalc_run_72_40_3.down
theorem row_72_40 : Rows 72 40 41 := single (bind run_72_40_0 (bind run_72_40_1 (bind run_72_40_2 run_72_40_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_128_0 : PLift (cut 74 128 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_128_0 : cut 74 128 0 9 = true := vizMemCalc_run_74_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_128_1 : PLift (rest 74 128 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_128_1 : rest 74 128 9 = true := vizMemCalc_run_74_128_1.down
theorem row_74_128 : Rows 74 128 129 := single (bind run_74_128_0 run_74_128_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_1_0 : PLift (rest 75 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_1_0 : rest 75 1 0 = true := vizMemCalc_run_75_1_0.down
theorem row_75_1 : Rows 75 1 2 := single run_75_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_16_0 : PLift (rest 80 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_16_0 : rest 80 16 0 = true := vizMemCalc_run_80_16_0.down
theorem row_80_16 : Rows 80 16 17 := single run_80_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_1 : PLift (many 81 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_1 : many 81 1 2 = true := vizMemCalc_run_81_1.down
theorem row_81_1 : Rows 81 1 3 := block run_81_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_22_0 : PLift (cut 82 22 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_22_0 : cut 82 22 0 23 = true := vizMemCalc_run_82_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_22_1 : PLift (cut 82 22 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_22_1 : cut 82 22 23 9 = true := vizMemCalc_run_82_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_22_2 : PLift (rest 82 22 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_22_2 : rest 82 22 32 = true := vizMemCalc_run_82_22_2.down
theorem row_82_22 : Rows 82 22 23 := single (bind run_82_22_0 (bind run_82_22_1 run_82_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_11 : PLift (many 85 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_85_11 : many 85 11 2 = true := vizMemCalc_run_85_11.down
theorem row_85_11 : Rows 85 11 13 := block run_85_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_30_0 : PLift (cut 86 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_30_0 : cut 86 30 0 19 = true := vizMemCalc_run_86_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_30_1 : PLift (rest 86 30 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_30_1 : rest 86 30 19 = true := vizMemCalc_run_86_30_1.down
theorem row_86_30 : Rows 86 30 31 := single (bind run_86_30_0 run_86_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_18_0 : PLift (cut 87 18 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_18_0 : cut 87 18 0 18 = true := vizMemCalc_run_87_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_18_1 : PLift (rest 87 18 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_18_1 : rest 87 18 18 = true := vizMemCalc_run_87_18_1.down
theorem row_87_18 : Rows 87 18 19 := single (bind run_87_18_0 run_87_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_60_0 : PLift (cut 87 60 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_60_0 : cut 87 60 0 18 = true := vizMemCalc_run_87_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_60_1 : PLift (cut 87 60 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_60_1 : cut 87 60 18 5 = true := vizMemCalc_run_87_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_60_2 : PLift (cut 87 60 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_60_2 : cut 87 60 23 11 = true := vizMemCalc_run_87_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_60_3 : PLift (rest 87 60 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_60_3 : rest 87 60 34 = true := vizMemCalc_run_87_60_3.down
theorem row_87_60 : Rows 87 60 61 := single (bind run_87_60_0 (bind run_87_60_1 (bind run_87_60_2 run_87_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_23_0 : PLift (cut 88 23 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_23_0 : cut 88 23 0 36 = true := vizMemCalc_run_88_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_23_1 : PLift (rest 88 23 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_23_1 : rest 88 23 36 = true := vizMemCalc_run_88_23_1.down
theorem row_88_23 : Rows 88 23 24 := single (bind run_88_23_0 run_88_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_107_0 : PLift (cut 88 107 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_107_0 : cut 88 107 0 7 = true := vizMemCalc_run_88_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_107_1 : PLift (cut 88 107 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_107_1 : cut 88 107 7 3 = true := vizMemCalc_run_88_107_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_107_2 : PLift (rest 88 107 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_107_2 : rest 88 107 10 = true := vizMemCalc_run_88_107_2.down
theorem row_88_107 : Rows 88 107 108 := single (bind run_88_107_0 (bind run_88_107_1 run_88_107_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_17_0 : PLift (cut 89 17 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_17_0 : cut 89 17 0 4 = true := vizMemCalc_run_89_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_17_1 : PLift (cut 89 17 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_17_1 : cut 89 17 4 1 = true := vizMemCalc_run_89_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_17_2 : PLift (cut 89 17 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_17_2 : cut 89 17 5 4 = true := vizMemCalc_run_89_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_17_3 : PLift (cut 89 17 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_17_3 : cut 89 17 9 1 = true := vizMemCalc_run_89_17_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_17_4 : PLift (cut 89 17 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_17_4 : cut 89 17 10 2 = true := vizMemCalc_run_89_17_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_17_5 : PLift (rest 89 17 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_17_5 : rest 89 17 12 = true := vizMemCalc_run_89_17_5.down
theorem row_89_17 : Rows 89 17 18 := single (bind run_89_17_0 (bind run_89_17_1 (bind run_89_17_2 (bind run_89_17_3 (bind run_89_17_4 run_89_17_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_44_0 : PLift (cut 89 44 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_44_0 : cut 89 44 0 25 = true := vizMemCalc_run_89_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_44_1 : PLift (rest 89 44 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_44_1 : rest 89 44 25 = true := vizMemCalc_run_89_44_1.down
theorem row_89_44 : Rows 89 44 45 := single (bind run_89_44_0 run_89_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_87_0 : PLift (cut 89 87 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_87_0 : cut 89 87 0 7 = true := vizMemCalc_run_89_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_87_1 : PLift (rest 89 87 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_87_1 : rest 89 87 7 = true := vizMemCalc_run_89_87_1.down
theorem row_89_87 : Rows 89 87 88 := single (bind run_89_87_0 run_89_87_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_51_0 : PLift (cut 90 51 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_51_0 : cut 90 51 0 28 = true := vizMemCalc_run_90_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_51_1 : PLift (cut 90 51 28 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_51_1 : cut 90 51 28 17 = true := vizMemCalc_run_90_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_51_2 : PLift (rest 90 51 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_51_2 : rest 90 51 45 = true := vizMemCalc_run_90_51_2.down
theorem row_90_51 : Rows 90 51 52 := single (bind run_90_51_0 (bind run_90_51_1 run_90_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_98_0 : PLift (cut 90 98 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_98_0 : cut 90 98 0 9 = true := vizMemCalc_run_90_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_98_1 : PLift (rest 90 98 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_98_1 : rest 90 98 9 = true := vizMemCalc_run_90_98_1.down
theorem row_90_98 : Rows 90 98 99 := single (bind run_90_98_0 run_90_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_0_0 : PLift (rest 93 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_0_0 : rest 93 0 0 = true := vizMemCalc_run_93_0_0.down
theorem row_93_0 : Rows 93 0 1 := single run_93_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_20_0 : PLift (cut 98 20 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_20_0 : cut 98 20 0 9 = true := vizMemCalc_run_98_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_20_1 : PLift (cut 98 20 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_20_1 : cut 98 20 9 8 = true := vizMemCalc_run_98_20_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_20_2 : PLift (cut 98 20 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_20_2 : cut 98 20 17 5 = true := vizMemCalc_run_98_20_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_20_3 : PLift (rest 98 20 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_20_3 : rest 98 20 22 = true := vizMemCalc_run_98_20_3.down
theorem row_98_20 : Rows 98 20 21 := single (bind run_98_20_0 (bind run_98_20_1 (bind run_98_20_2 run_98_20_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_31_0 : PLift (cut 98 31 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_31_0 : cut 98 31 0 20 = true := vizMemCalc_run_98_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_31_1 : PLift (rest 98 31 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_31_1 : rest 98 31 20 = true := vizMemCalc_run_98_31_1.down
theorem row_98_31 : Rows 98 31 32 := single (bind run_98_31_0 run_98_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_87_0 : PLift (cut 98 87 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_87_0 : cut 98 87 0 14 = true := vizMemCalc_run_98_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_87_1 : PLift (cut 98 87 14 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_87_1 : cut 98 87 14 3 = true := vizMemCalc_run_98_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_87_2 : PLift (rest 98 87 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_87_2 : rest 98 87 17 = true := vizMemCalc_run_98_87_2.down
theorem row_98_87 : Rows 98 87 88 := single (bind run_98_87_0 (bind run_98_87_1 run_98_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_72 : PLift (many 101 72 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_72 : many 101 72 3 = true := vizMemCalc_run_101_72.down
theorem row_101_72 : Rows 101 72 75 := block run_101_72

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_43_0 : PLift (cut 102 43 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_43_0 : cut 102 43 0 32 = true := vizMemCalc_run_102_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_43_1 : PLift (rest 102 43 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_43_1 : rest 102 43 32 = true := vizMemCalc_run_102_43_1.down
theorem row_102_43 : Rows 102 43 44 := single (bind run_102_43_0 run_102_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_55_0 : PLift (cut 102 55 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_55_0 : cut 102 55 0 9 = true := vizMemCalc_run_102_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_55_1 : PLift (cut 102 55 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_55_1 : cut 102 55 9 12 = true := vizMemCalc_run_102_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_55_2 : PLift (cut 102 55 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_55_2 : cut 102 55 21 6 = true := vizMemCalc_run_102_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_55_3 : PLift (cut 102 55 27 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_55_3 : cut 102 55 27 6 = true := vizMemCalc_run_102_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_55_4 : PLift (rest 102 55 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_55_4 : rest 102 55 33 = true := vizMemCalc_run_102_55_4.down
theorem row_102_55 : Rows 102 55 56 := single (bind run_102_55_0 (bind run_102_55_1 (bind run_102_55_2 (bind run_102_55_3 run_102_55_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_117_0 : PLift (rest 102 117 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_117_0 : rest 102 117 0 = true := vizMemCalc_run_102_117_0.down
theorem row_102_117 : Rows 102 117 118 := single run_102_117_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_1 : PLift (many 103 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_1 : many 103 1 2 = true := vizMemCalc_run_103_1.down
theorem row_103_1 : Rows 103 1 3 := block run_103_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_62 : PLift (many 103 62 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_62 : many 103 62 2 = true := vizMemCalc_run_103_62.down
theorem row_103_62 : Rows 103 62 64 := block run_103_62

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_75_0 : PLift (cut 103 75 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_75_0 : cut 103 75 0 16 = true := vizMemCalc_run_103_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_75_1 : PLift (rest 103 75 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_75_1 : rest 103 75 16 = true := vizMemCalc_run_103_75_1.down
theorem row_103_75 : Rows 103 75 76 := single (bind run_103_75_0 run_103_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_95_0 : PLift (rest 103 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_95_0 : rest 103 95 0 = true := vizMemCalc_run_103_95_0.down
theorem row_103_95 : Rows 103 95 96 := single run_103_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_15_0 : PLift (cut 105 15 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_15_0 : cut 105 15 0 27 = true := vizMemCalc_run_105_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_15_1 : PLift (rest 105 15 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_15_1 : rest 105 15 27 = true := vizMemCalc_run_105_15_1.down
theorem row_105_15 : Rows 105 15 16 := single (bind run_105_15_0 run_105_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_4_0 : PLift (rest 113 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_4_0 : rest 113 4 0 = true := vizMemCalc_run_113_4_0.down
theorem row_113_4 : Rows 113 4 5 := single run_113_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_85_0 : PLift (cut 118 85 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_85_0 : cut 118 85 0 4 = true := vizMemCalc_run_118_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_85_1 : PLift (cut 118 85 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_85_1 : cut 118 85 4 2 = true := vizMemCalc_run_118_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_85_2 : PLift (cut 118 85 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_85_2 : cut 118 85 6 3 = true := vizMemCalc_run_118_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_85_3 : PLift (cut 118 85 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_85_3 : cut 118 85 9 4 = true := vizMemCalc_run_118_85_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_85_4 : PLift (cut 118 85 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_85_4 : cut 118 85 13 5 = true := vizMemCalc_run_118_85_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_85_5 : PLift (rest 118 85 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_85_5 : rest 118 85 18 = true := vizMemCalc_run_118_85_5.down
theorem row_118_85 : Rows 118 85 86 := single (bind run_118_85_0 (bind run_118_85_1 (bind run_118_85_2 (bind run_118_85_3 (bind run_118_85_4 run_118_85_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_130 : PLift (many 119 130 35 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_119_130 : many 119 130 35 = true := vizMemCalc_run_119_130.down
theorem row_119_130 : Rows 119 130 165 := block run_119_130

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_29_0 : PLift (cut 122 29 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_29_0 : cut 122 29 0 14 = true := vizMemCalc_run_122_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_29_1 : PLift (rest 122 29 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_29_1 : rest 122 29 14 = true := vizMemCalc_run_122_29_1.down
theorem row_122_29 : Rows 122 29 30 := single (bind run_122_29_0 run_122_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_58_0 : PLift (cut 122 58 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_58_0 : cut 122 58 0 21 = true := vizMemCalc_run_122_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_58_1 : PLift (rest 122 58 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_58_1 : rest 122 58 21 = true := vizMemCalc_run_122_58_1.down
theorem row_122_58 : Rows 122 58 59 := single (bind run_122_58_0 run_122_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_27_0 : PLift (rest 123 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_27_0 : rest 123 27 0 = true := vizMemCalc_run_123_27_0.down
theorem row_123_27 : Rows 123 27 28 := single run_123_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_9_0 : PLift (cut 125 9 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_9_0 : cut 125 9 0 10 = true := vizMemCalc_run_125_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_9_1 : PLift (cut 125 9 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_9_1 : cut 125 9 10 6 = true := vizMemCalc_run_125_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_9_2 : PLift (rest 125 9 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_9_2 : rest 125 9 16 = true := vizMemCalc_run_125_9_2.down
theorem row_125_9 : Rows 125 9 10 := single (bind run_125_9_0 (bind run_125_9_1 run_125_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_26_0 : PLift (cut 125 26 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_26_0 : cut 125 26 0 28 = true := vizMemCalc_run_125_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_26_1 : PLift (rest 125 26 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_26_1 : rest 125 26 28 = true := vizMemCalc_run_125_26_1.down
theorem row_125_26 : Rows 125 26 27 := single (bind run_125_26_0 run_125_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_44_0 : PLift (cut 129 44 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_44_0 : cut 129 44 0 27 = true := vizMemCalc_run_129_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_44_1 : PLift (rest 129 44 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_44_1 : rest 129 44 27 = true := vizMemCalc_run_129_44_1.down
theorem row_129_44 : Rows 129 44 45 := single (bind run_129_44_0 run_129_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_81_0 : PLift (cut 129 81 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_81_0 : cut 129 81 0 6 = true := vizMemCalc_run_129_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_81_1 : PLift (cut 129 81 6 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_81_1 : cut 129 81 6 11 = true := vizMemCalc_run_129_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_81_2 : PLift (rest 129 81 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_81_2 : rest 129 81 17 = true := vizMemCalc_run_129_81_2.down
theorem row_129_81 : Rows 129 81 82 := single (bind run_129_81_0 (bind run_129_81_1 run_129_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_130_0 : PLift (cut 129 130 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_130_0 : cut 129 130 0 7 = true := vizMemCalc_run_129_130_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_130_1 : PLift (rest 129 130 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_130_1 : rest 129 130 7 = true := vizMemCalc_run_129_130_1.down
theorem row_129_130 : Rows 129 130 131 := single (bind run_129_130_0 run_129_130_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_9 : PLift (many 130 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_130_9 : many 130 9 2 = true := vizMemCalc_run_130_9.down
theorem row_130_9 : Rows 130 9 11 := block run_130_9


end KTen.SupportBatch
