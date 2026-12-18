import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_13_0_0 : PLift (rest 13 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_13_0_0 : rest 13 0 0 = true := vizMemCalc_run_13_0_0.down
theorem row_13_0 : Rows 13 0 1 := single run_13_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_18_19 : PLift (many 18 19 16 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_18_19 : many 18 19 16 = true := vizMemCalc_run_18_19.down
theorem row_18_19 : Rows 18 19 35 := block run_18_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_17_0 : PLift (cut 20 17 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_17_0 : cut 20 17 0 7 = true := vizMemCalc_run_20_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_17_1 : PLift (rest 20 17 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_17_1 : rest 20 17 7 = true := vizMemCalc_run_20_17_1.down
theorem row_20_17 : Rows 20 17 18 := single (bind run_20_17_0 run_20_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_36 : PLift (many 23 36 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_36 : many 23 36 9 = true := vizMemCalc_run_23_36.down
theorem row_23_36 : Rows 23 36 45 := block run_23_36

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_15_0 : PLift (cut 26 15 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_15_0 : cut 26 15 0 10 = true := vizMemCalc_run_26_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_15_1 : PLift (cut 26 15 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_15_1 : cut 26 15 10 6 = true := vizMemCalc_run_26_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_15_2 : PLift (cut 26 15 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_15_2 : cut 26 15 16 7 = true := vizMemCalc_run_26_15_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_15_3 : PLift (cut 26 15 23 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_15_3 : cut 26 15 23 7 = true := vizMemCalc_run_26_15_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_15_4 : PLift (rest 26 15 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_15_4 : rest 26 15 30 = true := vizMemCalc_run_26_15_4.down
theorem row_26_15 : Rows 26 15 16 := single (bind run_26_15_0 (bind run_26_15_1 (bind run_26_15_2 (bind run_26_15_3 run_26_15_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_7_0 : PLift (rest 27 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_7_0 : rest 27 7 0 = true := vizMemCalc_run_27_7_0.down
theorem row_27_7 : Rows 27 7 8 := single run_27_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_10 : PLift (many 27 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_10 : many 27 10 2 = true := vizMemCalc_run_27_10.down
theorem row_27_10 : Rows 27 10 12 := block run_27_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_20_0 : PLift (rest 28 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_20_0 : rest 28 20 0 = true := vizMemCalc_run_28_20_0.down
theorem row_28_20 : Rows 28 20 21 := single run_28_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_15 : PLift (many 40 15 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_40_15 : many 40 15 3 = true := vizMemCalc_run_40_15.down
theorem row_40_15 : Rows 40 15 18 := block run_40_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_9_0 : PLift (rest 45 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_9_0 : rest 45 9 0 = true := vizMemCalc_run_45_9_0.down
theorem row_45_9 : Rows 45 9 10 := single run_45_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_10 : PLift (many 45 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_10 : many 45 10 2 = true := vizMemCalc_run_45_10.down
theorem row_45_10 : Rows 45 10 12 := block run_45_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_103_0 : PLift (rest 45 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_103_0 : rest 45 103 0 = true := vizMemCalc_run_45_103_0.down
theorem row_45_103 : Rows 45 103 104 := single run_45_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_38_0 : PLift (cut 46 38 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_38_0 : cut 46 38 0 14 = true := vizMemCalc_run_46_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_38_1 : PLift (cut 46 38 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_38_1 : cut 46 38 14 10 = true := vizMemCalc_run_46_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_38_2 : PLift (rest 46 38 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_38_2 : rest 46 38 24 = true := vizMemCalc_run_46_38_2.down
theorem row_46_38 : Rows 46 38 39 := single (bind run_46_38_0 (bind run_46_38_1 run_46_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_76_0 : PLift (cut 46 76 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_76_0 : cut 46 76 0 9 = true := vizMemCalc_run_46_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_76_1 : PLift (rest 46 76 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_76_1 : rest 46 76 9 = true := vizMemCalc_run_46_76_1.down
theorem row_46_76 : Rows 46 76 77 := single (bind run_46_76_0 run_46_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_11_0 : PLift (rest 47 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_11_0 : rest 47 11 0 = true := vizMemCalc_run_47_11_0.down
theorem row_47_11 : Rows 47 11 12 := single run_47_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_20_0 : PLift (rest 47 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_20_0 : rest 47 20 0 = true := vizMemCalc_run_47_20_0.down
theorem row_47_20 : Rows 47 20 21 := single run_47_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_64_0 : PLift (rest 48 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_64_0 : rest 48 64 0 = true := vizMemCalc_run_48_64_0.down
theorem row_48_64 : Rows 48 64 65 := single run_48_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_84_0 : PLift (cut 48 84 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_84_0 : cut 48 84 0 7 = true := vizMemCalc_run_48_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_84_1 : PLift (cut 48 84 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_84_1 : cut 48 84 7 5 = true := vizMemCalc_run_48_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_84_2 : PLift (cut 48 84 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_84_2 : cut 48 84 12 8 = true := vizMemCalc_run_48_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_84_3 : PLift (rest 48 84 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_84_3 : rest 48 84 20 = true := vizMemCalc_run_48_84_3.down
theorem row_48_84 : Rows 48 84 85 := single (bind run_48_84_0 (bind run_48_84_1 (bind run_48_84_2 run_48_84_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_52_0 : PLift (cut 50 52 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_52_0 : cut 50 52 0 16 = true := vizMemCalc_run_50_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_52_1 : PLift (cut 50 52 16 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_52_1 : cut 50 52 16 14 = true := vizMemCalc_run_50_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_52_2 : PLift (cut 50 52 30 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_52_2 : cut 50 52 30 10 = true := vizMemCalc_run_50_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_52_3 : PLift (rest 50 52 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_52_3 : rest 50 52 40 = true := vizMemCalc_run_50_52_3.down
theorem row_50_52 : Rows 50 52 53 := single (bind run_50_52_0 (bind run_50_52_1 (bind run_50_52_2 run_50_52_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_30_0 : PLift (cut 51 30 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_30_0 : cut 51 30 0 12 = true := vizMemCalc_run_51_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_30_1 : PLift (rest 51 30 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_30_1 : rest 51 30 12 = true := vizMemCalc_run_51_30_1.down
theorem row_51_30 : Rows 51 30 31 := single (bind run_51_30_0 run_51_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_48_0 : PLift (cut 51 48 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_48_0 : cut 51 48 0 21 = true := vizMemCalc_run_51_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_48_1 : PLift (rest 51 48 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_48_1 : rest 51 48 21 = true := vizMemCalc_run_51_48_1.down
theorem row_51_48 : Rows 51 48 49 := single (bind run_51_48_0 run_51_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_78_0 : PLift (cut 51 78 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_78_0 : cut 51 78 0 8 = true := vizMemCalc_run_51_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_78_1 : PLift (rest 51 78 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_78_1 : rest 51 78 8 = true := vizMemCalc_run_51_78_1.down
theorem row_51_78 : Rows 51 78 79 := single (bind run_51_78_0 run_51_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_57_0 : PLift (cut 52 57 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_57_0 : cut 52 57 0 8 = true := vizMemCalc_run_52_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_57_1 : PLift (cut 52 57 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_57_1 : cut 52 57 8 5 = true := vizMemCalc_run_52_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_57_2 : PLift (cut 52 57 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_57_2 : cut 52 57 13 14 = true := vizMemCalc_run_52_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_57_3 : PLift (cut 52 57 27 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_57_3 : cut 52 57 27 11 = true := vizMemCalc_run_52_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_57_4 : PLift (cut 52 57 38 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_57_4 : cut 52 57 38 4 = true := vizMemCalc_run_52_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_57_5 : PLift (cut 52 57 42 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_57_5 : cut 52 57 42 6 = true := vizMemCalc_run_52_57_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_57_6 : PLift (rest 52 57 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_57_6 : rest 52 57 48 = true := vizMemCalc_run_52_57_6.down
theorem row_52_57 : Rows 52 57 58 := single (bind run_52_57_0 (bind run_52_57_1 (bind run_52_57_2 (bind run_52_57_3 (bind run_52_57_4 (bind run_52_57_5 run_52_57_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_100 : PLift (many 52 100 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_52_100 : many 52 100 3 = true := vizMemCalc_run_52_100.down
theorem row_52_100 : Rows 52 100 103 := block run_52_100

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_133_0 : PLift (cut 52 133 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_133_0 : cut 52 133 0 9 = true := vizMemCalc_run_52_133_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_133_1 : PLift (rest 52 133 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_133_1 : rest 52 133 9 = true := vizMemCalc_run_52_133_1.down
theorem row_52_133 : Rows 52 133 134 := single (bind run_52_133_0 run_52_133_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_33_0 : PLift (cut 54 33 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_33_0 : cut 54 33 0 27 = true := vizMemCalc_run_54_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_33_1 : PLift (rest 54 33 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_33_1 : rest 54 33 27 = true := vizMemCalc_run_54_33_1.down
theorem row_54_33 : Rows 54 33 34 := single (bind run_54_33_0 run_54_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_37_0 : PLift (cut 54 37 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_37_0 : cut 54 37 0 19 = true := vizMemCalc_run_54_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_37_1 : PLift (cut 54 37 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_37_1 : cut 54 37 19 2 = true := vizMemCalc_run_54_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_37_2 : PLift (cut 54 37 21 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_37_2 : cut 54 37 21 11 = true := vizMemCalc_run_54_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_37_3 : PLift (rest 54 37 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_37_3 : rest 54 37 32 = true := vizMemCalc_run_54_37_3.down
theorem row_54_37 : Rows 54 37 38 := single (bind run_54_37_0 (bind run_54_37_1 (bind run_54_37_2 run_54_37_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_38_0 : PLift (rest 55 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_38_0 : rest 55 38 0 = true := vizMemCalc_run_55_38_0.down
theorem row_55_38 : Rows 55 38 39 := single run_55_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_44_0 : PLift (cut 55 44 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_44_0 : cut 55 44 0 30 = true := vizMemCalc_run_55_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_44_1 : PLift (rest 55 44 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_44_1 : rest 55 44 30 = true := vizMemCalc_run_55_44_1.down
theorem row_55_44 : Rows 55 44 45 := single (bind run_55_44_0 run_55_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_89 : PLift (many 55 89 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_89 : many 55 89 2 = true := vizMemCalc_run_55_89.down
theorem row_55_89 : Rows 55 89 91 := block run_55_89

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_43_0 : PLift (cut 58 43 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_43_0 : cut 58 43 0 12 = true := vizMemCalc_run_58_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_43_1 : PLift (cut 58 43 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_43_1 : cut 58 43 12 11 = true := vizMemCalc_run_58_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_43_2 : PLift (rest 58 43 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_43_2 : rest 58 43 23 = true := vizMemCalc_run_58_43_2.down
theorem row_58_43 : Rows 58 43 44 := single (bind run_58_43_0 (bind run_58_43_1 run_58_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_49_0 : PLift (cut 58 49 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_49_0 : cut 58 49 0 30 = true := vizMemCalc_run_58_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_49_1 : PLift (cut 58 49 30 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_49_1 : cut 58 49 30 10 = true := vizMemCalc_run_58_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_49_2 : PLift (rest 58 49 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_49_2 : rest 58 49 40 = true := vizMemCalc_run_58_49_2.down
theorem row_58_49 : Rows 58 49 50 := single (bind run_58_49_0 (bind run_58_49_1 run_58_49_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_3_0 : PLift (cut 59 3 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_3_0 : cut 59 3 0 10 = true := vizMemCalc_run_59_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_3_1 : PLift (cut 59 3 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_3_1 : cut 59 3 10 3 = true := vizMemCalc_run_59_3_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_3_2 : PLift (cut 59 3 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_3_2 : cut 59 3 13 5 = true := vizMemCalc_run_59_3_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_3_3 : PLift (cut 59 3 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_3_3 : cut 59 3 18 8 = true := vizMemCalc_run_59_3_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_3_4 : PLift (cut 59 3 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_3_4 : cut 59 3 26 6 = true := vizMemCalc_run_59_3_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_3_5 : PLift (rest 59 3 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_3_5 : rest 59 3 32 = true := vizMemCalc_run_59_3_5.down
theorem row_59_3 : Rows 59 3 4 := single (bind run_59_3_0 (bind run_59_3_1 (bind run_59_3_2 (bind run_59_3_3 (bind run_59_3_4 run_59_3_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_38_0 : PLift (cut 69 38 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_38_0 : cut 69 38 0 23 = true := vizMemCalc_run_69_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_38_1 : PLift (rest 69 38 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_38_1 : rest 69 38 23 = true := vizMemCalc_run_69_38_1.down
theorem row_69_38 : Rows 69 38 39 := single (bind run_69_38_0 run_69_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_23_0 : PLift (cut 70 23 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_23_0 : cut 70 23 0 21 = true := vizMemCalc_run_70_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_23_1 : PLift (rest 70 23 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_23_1 : rest 70 23 21 = true := vizMemCalc_run_70_23_1.down
theorem row_70_23 : Rows 70 23 24 := single (bind run_70_23_0 run_70_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_39_0 : PLift (cut 70 39 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_39_0 : cut 70 39 0 21 = true := vizMemCalc_run_70_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_39_1 : PLift (rest 70 39 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_39_1 : rest 70 39 21 = true := vizMemCalc_run_70_39_1.down
theorem row_70_39 : Rows 70 39 40 := single (bind run_70_39_0 run_70_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_53_0 : PLift (rest 70 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_53_0 : rest 70 53 0 = true := vizMemCalc_run_70_53_0.down
theorem row_70_53 : Rows 70 53 54 := single run_70_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_63_0 : PLift (rest 70 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_63_0 : rest 70 63 0 = true := vizMemCalc_run_70_63_0.down
theorem row_70_63 : Rows 70 63 64 := single run_70_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_70 : PLift (many 70 70 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_70 : many 70 70 2 = true := vizMemCalc_run_70_70.down
theorem row_70_70 : Rows 70 70 72 := block run_70_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_3_0 : PLift (cut 72 3 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_3_0 : cut 72 3 0 26 = true := vizMemCalc_run_72_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_3_1 : PLift (rest 72 3 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_3_1 : rest 72 3 26 = true := vizMemCalc_run_72_3_1.down
theorem row_72_3 : Rows 72 3 4 := single (bind run_72_3_0 run_72_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_124_0 : PLift (cut 72 124 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_124_0 : cut 72 124 0 6 = true := vizMemCalc_run_72_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_124_1 : PLift (rest 72 124 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_124_1 : rest 72 124 6 = true := vizMemCalc_run_72_124_1.down
theorem row_72_124 : Rows 72 124 125 := single (bind run_72_124_0 run_72_124_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_1_0 : PLift (cut 74 1 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_1_0 : cut 74 1 0 16 = true := vizMemCalc_run_74_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_1_1 : PLift (cut 74 1 16 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_1_1 : cut 74 1 16 14 = true := vizMemCalc_run_74_1_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_1_2 : PLift (cut 74 1 30 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_1_2 : cut 74 1 30 7 = true := vizMemCalc_run_74_1_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_1_3 : PLift (rest 74 1 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_1_3 : rest 74 1 37 = true := vizMemCalc_run_74_1_3.down
theorem row_74_1 : Rows 74 1 2 := single (bind run_74_1_0 (bind run_74_1_1 (bind run_74_1_2 run_74_1_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_35_0 : PLift (rest 74 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_35_0 : rest 74 35 0 = true := vizMemCalc_run_74_35_0.down
theorem row_74_35 : Rows 74 35 36 := single run_74_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_40_0 : PLift (cut 74 40 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_40_0 : cut 74 40 0 26 = true := vizMemCalc_run_74_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_40_1 : PLift (cut 74 40 26 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_40_1 : cut 74 40 26 12 = true := vizMemCalc_run_74_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_40_2 : PLift (rest 74 40 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_40_2 : rest 74 40 38 = true := vizMemCalc_run_74_40_2.down
theorem row_74_40 : Rows 74 40 41 := single (bind run_74_40_0 (bind run_74_40_1 run_74_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_133_0 : PLift (rest 74 133 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_133_0 : rest 74 133 0 = true := vizMemCalc_run_74_133_0.down
theorem row_74_133 : Rows 74 133 134 := single run_74_133_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_49_0 : PLift (cut 75 49 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_49_0 : cut 75 49 0 13 = true := vizMemCalc_run_75_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_49_1 : PLift (cut 75 49 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_49_1 : cut 75 49 13 4 = true := vizMemCalc_run_75_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_49_2 : PLift (cut 75 49 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_49_2 : cut 75 49 17 10 = true := vizMemCalc_run_75_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_49_3 : PLift (cut 75 49 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_49_3 : cut 75 49 27 7 = true := vizMemCalc_run_75_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_49_4 : PLift (rest 75 49 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_49_4 : rest 75 49 34 = true := vizMemCalc_run_75_49_4.down
theorem row_75_49 : Rows 75 49 50 := single (bind run_75_49_0 (bind run_75_49_1 (bind run_75_49_2 (bind run_75_49_3 run_75_49_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_80_0 : PLift (cut 75 80 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_80_0 : cut 75 80 0 8 = true := vizMemCalc_run_75_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_80_1 : PLift (cut 75 80 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_80_1 : cut 75 80 8 11 = true := vizMemCalc_run_75_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_80_2 : PLift (rest 75 80 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_80_2 : rest 75 80 19 = true := vizMemCalc_run_75_80_2.down
theorem row_75_80 : Rows 75 80 81 := single (bind run_75_80_0 (bind run_75_80_1 run_75_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_61_0 : PLift (cut 76 61 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_61_0 : cut 76 61 0 33 = true := vizMemCalc_run_76_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_61_1 : PLift (cut 76 61 33 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_61_1 : cut 76 61 33 21 = true := vizMemCalc_run_76_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_61_2 : PLift (rest 76 61 54 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_61_2 : rest 76 61 54 = true := vizMemCalc_run_76_61_2.down
theorem row_76_61 : Rows 76 61 62 := single (bind run_76_61_0 (bind run_76_61_1 run_76_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_106_0 : PLift (cut 76 106 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_106_0 : cut 76 106 0 5 = true := vizMemCalc_run_76_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_106_1 : PLift (rest 76 106 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_106_1 : rest 76 106 5 = true := vizMemCalc_run_76_106_1.down
theorem row_76_106 : Rows 76 106 107 := single (bind run_76_106_0 run_76_106_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_36_0 : PLift (rest 78 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_36_0 : rest 78 36 0 = true := vizMemCalc_run_78_36_0.down
theorem row_78_36 : Rows 78 36 37 := single run_78_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_15_0 : PLift (cut 81 15 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_15_0 : cut 81 15 0 6 = true := vizMemCalc_run_81_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_15_1 : PLift (rest 81 15 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_15_1 : rest 81 15 6 = true := vizMemCalc_run_81_15_1.down
theorem row_81_15 : Rows 81 15 16 := single (bind run_81_15_0 run_81_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_21_0 : PLift (rest 81 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_21_0 : rest 81 21 0 = true := vizMemCalc_run_81_21_0.down
theorem row_81_21 : Rows 81 21 22 := single run_81_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_82_0 : PLift (cut 82 82 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_82_0 : cut 82 82 0 22 = true := vizMemCalc_run_82_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_82_1 : PLift (rest 82 82 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_82_1 : rest 82 82 22 = true := vizMemCalc_run_82_82_1.down
theorem row_82_82 : Rows 82 82 83 := single (bind run_82_82_0 run_82_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_103_0 : PLift (rest 82 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_103_0 : rest 82 103 0 = true := vizMemCalc_run_82_103_0.down
theorem row_82_103 : Rows 82 103 104 := single run_82_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_71_0 : PLift (cut 88 71 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_71_0 : cut 88 71 0 8 = true := vizMemCalc_run_88_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_71_1 : PLift (rest 88 71 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_71_1 : rest 88 71 8 = true := vizMemCalc_run_88_71_1.down
theorem row_88_71 : Rows 88 71 72 := single (bind run_88_71_0 run_88_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_58_0 : PLift (cut 89 58 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_58_0 : cut 89 58 0 18 = true := vizMemCalc_run_89_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_58_1 : PLift (cut 89 58 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_58_1 : cut 89 58 18 5 = true := vizMemCalc_run_89_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_58_2 : PLift (cut 89 58 23 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_58_2 : cut 89 58 23 14 = true := vizMemCalc_run_89_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_58_3 : PLift (rest 89 58 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_58_3 : rest 89 58 37 = true := vizMemCalc_run_89_58_3.down
theorem row_89_58 : Rows 89 58 59 := single (bind run_89_58_0 (bind run_89_58_1 (bind run_89_58_2 run_89_58_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_8_0 : PLift (cut 90 8 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_8_0 : cut 90 8 0 23 = true := vizMemCalc_run_90_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_8_1 : PLift (rest 90 8 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_8_1 : rest 90 8 23 = true := vizMemCalc_run_90_8_1.down
theorem row_90_8 : Rows 90 8 9 := single (bind run_90_8_0 run_90_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_50_0 : PLift (cut 97 50 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_50_0 : cut 97 50 0 14 = true := vizMemCalc_run_97_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_50_1 : PLift (cut 97 50 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_50_1 : cut 97 50 14 10 = true := vizMemCalc_run_97_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_50_2 : PLift (cut 97 50 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_50_2 : cut 97 50 24 5 = true := vizMemCalc_run_97_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_50_3 : PLift (rest 97 50 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_50_3 : rest 97 50 29 = true := vizMemCalc_run_97_50_3.down
theorem row_97_50 : Rows 97 50 51 := single (bind run_97_50_0 (bind run_97_50_1 (bind run_97_50_2 run_97_50_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_81_0 : PLift (cut 97 81 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_81_0 : cut 97 81 0 5 = true := vizMemCalc_run_97_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_81_1 : PLift (cut 97 81 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_81_1 : cut 97 81 5 1 = true := vizMemCalc_run_97_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_81_2 : PLift (cut 97 81 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_81_2 : cut 97 81 6 3 = true := vizMemCalc_run_97_81_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_81_3 : PLift (cut 97 81 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_81_3 : cut 97 81 9 2 = true := vizMemCalc_run_97_81_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_81_4 : PLift (cut 97 81 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_81_4 : cut 97 81 11 3 = true := vizMemCalc_run_97_81_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_81_5 : PLift (rest 97 81 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_81_5 : rest 97 81 14 = true := vizMemCalc_run_97_81_5.down
theorem row_97_81 : Rows 97 81 82 := single (bind run_97_81_0 (bind run_97_81_1 (bind run_97_81_2 (bind run_97_81_3 (bind run_97_81_4 run_97_81_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_90 : PLift (many 97 90 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_90 : many 97 90 4 = true := vizMemCalc_run_97_90.down
theorem row_97_90 : Rows 97 90 94 := block run_97_90

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_26_0 : PLift (cut 98 26 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_26_0 : cut 98 26 0 19 = true := vizMemCalc_run_98_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_26_1 : PLift (cut 98 26 19 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_26_1 : cut 98 26 19 17 = true := vizMemCalc_run_98_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_26_2 : PLift (rest 98 26 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_26_2 : rest 98 26 36 = true := vizMemCalc_run_98_26_2.down
theorem row_98_26 : Rows 98 26 27 := single (bind run_98_26_0 (bind run_98_26_1 run_98_26_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_76_0 : PLift (cut 101 76 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_76_0 : cut 101 76 0 3 = true := vizMemCalc_run_101_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_76_1 : PLift (rest 101 76 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_76_1 : rest 101 76 3 = true := vizMemCalc_run_101_76_1.down
theorem row_101_76 : Rows 101 76 77 := single (bind run_101_76_0 run_101_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_52_0 : PLift (cut 102 52 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_52_0 : cut 102 52 0 23 = true := vizMemCalc_run_102_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_52_1 : PLift (cut 102 52 23 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_52_1 : cut 102 52 23 14 = true := vizMemCalc_run_102_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_52_2 : PLift (rest 102 52 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_52_2 : rest 102 52 37 = true := vizMemCalc_run_102_52_2.down
theorem row_102_52 : Rows 102 52 53 := single (bind run_102_52_0 (bind run_102_52_1 run_102_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_49_0 : PLift (cut 103 49 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_49_0 : cut 103 49 0 18 = true := vizMemCalc_run_103_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_49_1 : PLift (rest 103 49 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_49_1 : rest 103 49 18 = true := vizMemCalc_run_103_49_1.down
theorem row_103_49 : Rows 103 49 50 := single (bind run_103_49_0 run_103_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_45_0 : PLift (cut 118 45 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_45_0 : cut 118 45 0 6 = true := vizMemCalc_run_118_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_45_1 : PLift (cut 118 45 6 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_45_1 : cut 118 45 6 9 = true := vizMemCalc_run_118_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_45_2 : PLift (cut 118 45 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_45_2 : cut 118 45 15 9 = true := vizMemCalc_run_118_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_45_3 : PLift (cut 118 45 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_45_3 : cut 118 45 24 4 = true := vizMemCalc_run_118_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_45_4 : PLift (cut 118 45 28 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_45_4 : cut 118 45 28 6 = true := vizMemCalc_run_118_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_45_5 : PLift (cut 118 45 34 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_45_5 : cut 118 45 34 2 = true := vizMemCalc_run_118_45_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_45_6 : PLift (rest 118 45 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_45_6 : rest 118 45 36 = true := vizMemCalc_run_118_45_6.down
theorem row_118_45 : Rows 118 45 46 := single (bind run_118_45_0 (bind run_118_45_1 (bind run_118_45_2 (bind run_118_45_3 (bind run_118_45_4 (bind run_118_45_5 run_118_45_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_117_0 : PLift (rest 119 117 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_117_0 : rest 119 117 0 = true := vizMemCalc_run_119_117_0.down
theorem row_119_117 : Rows 119 117 118 := single run_119_117_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_119_0 : PLift (cut 119 119 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_119_0 : cut 119 119 0 8 = true := vizMemCalc_run_119_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_119_1 : PLift (rest 119 119 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_119_1 : rest 119 119 8 = true := vizMemCalc_run_119_119_1.down
theorem row_119_119 : Rows 119 119 120 := single (bind run_119_119_0 run_119_119_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_28_0 : PLift (cut 122 28 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_28_0 : cut 122 28 0 14 = true := vizMemCalc_run_122_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_28_1 : PLift (rest 122 28 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_28_1 : rest 122 28 14 = true := vizMemCalc_run_122_28_1.down
theorem row_122_28 : Rows 122 28 29 := single (bind run_122_28_0 run_122_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_33_0 : PLift (cut 122 33 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_33_0 : cut 122 33 0 18 = true := vizMemCalc_run_122_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_33_1 : PLift (cut 122 33 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_33_1 : cut 122 33 18 4 = true := vizMemCalc_run_122_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_33_2 : PLift (rest 122 33 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_33_2 : rest 122 33 22 = true := vizMemCalc_run_122_33_2.down
theorem row_122_33 : Rows 122 33 34 := single (bind run_122_33_0 (bind run_122_33_1 run_122_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_49_0 : PLift (cut 122 49 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_49_0 : cut 122 49 0 22 = true := vizMemCalc_run_122_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_49_1 : PLift (rest 122 49 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_49_1 : rest 122 49 22 = true := vizMemCalc_run_122_49_1.down
theorem row_122_49 : Rows 122 49 50 := single (bind run_122_49_0 run_122_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_11 : PLift (many 124 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_11 : many 124 11 2 = true := vizMemCalc_run_124_11.down
theorem row_124_11 : Rows 124 11 13 := block run_124_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_32_0 : PLift (rest 124 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_32_0 : rest 124 32 0 = true := vizMemCalc_run_124_32_0.down
theorem row_124_32 : Rows 124 32 33 := single run_124_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_94_0 : PLift (rest 125 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_94_0 : rest 125 94 0 = true := vizMemCalc_run_125_94_0.down
theorem row_125_94 : Rows 125 94 95 := single run_125_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_67 : PLift (many 126 67 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_67 : many 126 67 8 = true := vizMemCalc_run_126_67.down
theorem row_126_67 : Rows 126 67 75 := block run_126_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_20 : PLift (many 128 20 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_20 : many 128 20 3 = true := vizMemCalc_run_128_20.down
theorem row_128_20 : Rows 128 20 23 := block run_128_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_62_0 : PLift (cut 128 62 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_62_0 : cut 128 62 0 6 = true := vizMemCalc_run_128_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_62_1 : PLift (cut 128 62 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_62_1 : cut 128 62 6 4 = true := vizMemCalc_run_128_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_62_2 : PLift (rest 128 62 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_62_2 : rest 128 62 10 = true := vizMemCalc_run_128_62_2.down
theorem row_128_62 : Rows 128 62 63 := single (bind run_128_62_0 (bind run_128_62_1 run_128_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_50_0 : PLift (cut 129 50 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_50_0 : cut 129 50 0 22 = true := vizMemCalc_run_129_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_50_1 : PLift (cut 129 50 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_50_1 : cut 129 50 22 11 = true := vizMemCalc_run_129_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_50_2 : PLift (cut 129 50 33 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_50_2 : cut 129 50 33 12 = true := vizMemCalc_run_129_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_50_3 : PLift (rest 129 50 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_50_3 : rest 129 50 45 = true := vizMemCalc_run_129_50_3.down
theorem row_129_50 : Rows 129 50 51 := single (bind run_129_50_0 (bind run_129_50_1 (bind run_129_50_2 run_129_50_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_16 : PLift (many 130 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_130_16 : many 130 16 2 = true := vizMemCalc_run_130_16.down
theorem row_130_16 : Rows 130 16 18 := block run_130_16


end KTen.SupportBatch
