import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_6_0 : PLift (rest 17 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_17_6_0 : rest 17 6 0 = true := vizMemCalc_run_17_6_0.down
theorem row_17_6 : Rows 17 6 7 := single run_17_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_26 : PLift (many 17 26 12 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_17_26 : many 17 26 12 = true := vizMemCalc_run_17_26.down
theorem row_17_26 : Rows 17 26 38 := block run_17_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_26 : PLift (many 22 26 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_22_26 : many 22 26 11 = true := vizMemCalc_run_22_26.down
theorem row_22_26 : Rows 22 26 37 := block run_22_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_7 : PLift (many 25 7 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_7 : many 25 7 2 = true := vizMemCalc_run_25_7.down
theorem row_25_7 : Rows 25 7 9 := block run_25_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_40_0 : PLift (cut 28 40 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_40_0 : cut 28 40 0 18 = true := vizMemCalc_run_28_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_40_1 : PLift (cut 28 40 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_40_1 : cut 28 40 18 4 = true := vizMemCalc_run_28_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_40_2 : PLift (rest 28 40 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_40_2 : rest 28 40 22 = true := vizMemCalc_run_28_40_2.down
theorem row_28_40 : Rows 28 40 41 := single (bind run_28_40_0 (bind run_28_40_1 run_28_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_18_0 : PLift (cut 36 18 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_18_0 : cut 36 18 0 25 = true := vizMemCalc_run_36_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_18_1 : PLift (rest 36 18 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_18_1 : rest 36 18 25 = true := vizMemCalc_run_36_18_1.down
theorem row_36_18 : Rows 36 18 19 := single (bind run_36_18_0 run_36_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_106 : PLift (many 46 106 23 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_106 : many 46 106 23 = true := vizMemCalc_run_46_106.down
theorem row_46_106 : Rows 46 106 129 := block run_46_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_18 : PLift (many 47 18 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_18 : many 47 18 2 = true := vizMemCalc_run_47_18.down
theorem row_47_18 : Rows 47 18 20 := block run_47_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_80_0 : PLift (cut 47 80 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_80_0 : cut 47 80 0 20 = true := vizMemCalc_run_47_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_80_1 : PLift (rest 47 80 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_80_1 : rest 47 80 20 = true := vizMemCalc_run_47_80_1.down
theorem row_47_80 : Rows 47 80 81 := single (bind run_47_80_0 run_47_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_7_0 : PLift (cut 48 7 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_7_0 : cut 48 7 0 12 = true := vizMemCalc_run_48_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_7_1 : PLift (cut 48 7 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_7_1 : cut 48 7 12 9 = true := vizMemCalc_run_48_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_7_2 : PLift (rest 48 7 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_7_2 : rest 48 7 21 = true := vizMemCalc_run_48_7_2.down
theorem row_48_7 : Rows 48 7 8 := single (bind run_48_7_0 (bind run_48_7_1 run_48_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_26_0 : PLift (cut 48 26 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_26_0 : cut 48 26 0 12 = true := vizMemCalc_run_48_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_26_1 : PLift (cut 48 26 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_26_1 : cut 48 26 12 10 = true := vizMemCalc_run_48_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_26_2 : PLift (cut 48 26 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_26_2 : cut 48 26 22 4 = true := vizMemCalc_run_48_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_26_3 : PLift (rest 48 26 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_26_3 : rest 48 26 26 = true := vizMemCalc_run_48_26_3.down
theorem row_48_26 : Rows 48 26 27 := single (bind run_48_26_0 (bind run_48_26_1 (bind run_48_26_2 run_48_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_92_0 : PLift (cut 50 92 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_92_0 : cut 50 92 0 10 = true := vizMemCalc_run_50_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_92_1 : PLift (cut 50 92 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_92_1 : cut 50 92 10 9 = true := vizMemCalc_run_50_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_92_2 : PLift (rest 50 92 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_92_2 : rest 50 92 19 = true := vizMemCalc_run_50_92_2.down
theorem row_50_92 : Rows 50 92 93 := single (bind run_50_92_0 (bind run_50_92_1 run_50_92_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_122_0 : PLift (cut 50 122 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_122_0 : cut 50 122 0 4 = true := vizMemCalc_run_50_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_122_1 : PLift (cut 50 122 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_122_1 : cut 50 122 4 2 = true := vizMemCalc_run_50_122_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_122_2 : PLift (cut 50 122 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_122_2 : cut 50 122 6 4 = true := vizMemCalc_run_50_122_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_122_3 : PLift (rest 50 122 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_122_3 : rest 50 122 10 = true := vizMemCalc_run_50_122_3.down
theorem row_50_122 : Rows 50 122 123 := single (bind run_50_122_0 (bind run_50_122_1 (bind run_50_122_2 run_50_122_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_73_0 : PLift (cut 51 73 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_73_0 : cut 51 73 0 10 = true := vizMemCalc_run_51_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_73_1 : PLift (cut 51 73 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_73_1 : cut 51 73 10 2 = true := vizMemCalc_run_51_73_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_73_2 : PLift (rest 51 73 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_73_2 : rest 51 73 12 = true := vizMemCalc_run_51_73_2.down
theorem row_51_73 : Rows 51 73 74 := single (bind run_51_73_0 (bind run_51_73_1 run_51_73_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_73_0 : PLift (rest 52 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_73_0 : rest 52 73 0 = true := vizMemCalc_run_52_73_0.down
theorem row_52_73 : Rows 52 73 74 := single run_52_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_127_0 : PLift (cut 52 127 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_127_0 : cut 52 127 0 8 = true := vizMemCalc_run_52_127_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_127_1 : PLift (rest 52 127 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_127_1 : rest 52 127 8 = true := vizMemCalc_run_52_127_1.down
theorem row_52_127 : Rows 52 127 128 := single (bind run_52_127_0 run_52_127_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_35_0 : PLift (cut 54 35 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_35_0 : cut 54 35 0 25 = true := vizMemCalc_run_54_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_35_1 : PLift (rest 54 35 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_35_1 : rest 54 35 25 = true := vizMemCalc_run_54_35_1.down
theorem row_54_35 : Rows 54 35 36 := single (bind run_54_35_0 run_54_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_54_0 : PLift (rest 54 54 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_54_0 : rest 54 54 0 = true := vizMemCalc_run_54_54_0.down
theorem row_54_54 : Rows 54 54 55 := single run_54_54_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_84_0 : PLift (cut 55 84 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_84_0 : cut 55 84 0 5 = true := vizMemCalc_run_55_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_84_1 : PLift (rest 55 84 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_84_1 : rest 55 84 5 = true := vizMemCalc_run_55_84_1.down
theorem row_55_84 : Rows 55 84 85 := single (bind run_55_84_0 run_55_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_17_0 : PLift (cut 59 17 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_17_0 : cut 59 17 0 22 = true := vizMemCalc_run_59_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_17_1 : PLift (rest 59 17 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_17_1 : rest 59 17 22 = true := vizMemCalc_run_59_17_1.down
theorem row_59_17 : Rows 59 17 18 := single (bind run_59_17_0 run_59_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_38_0 : PLift (rest 63 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_38_0 : rest 63 38 0 = true := vizMemCalc_run_63_38_0.down
theorem row_63_38 : Rows 63 38 39 := single run_63_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_10 : PLift (many 67 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_10 : many 67 10 2 = true := vizMemCalc_run_67_10.down
theorem row_67_10 : Rows 67 10 12 := block run_67_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_2_0 : PLift (cut 69 2 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_2_0 : cut 69 2 0 10 = true := vizMemCalc_run_69_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_2_1 : PLift (rest 69 2 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_2_1 : rest 69 2 10 = true := vizMemCalc_run_69_2_1.down
theorem row_69_2 : Rows 69 2 3 := single (bind run_69_2_0 run_69_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_106_0 : PLift (cut 70 106 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_106_0 : cut 70 106 0 5 = true := vizMemCalc_run_70_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_106_1 : PLift (cut 70 106 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_106_1 : cut 70 106 5 3 = true := vizMemCalc_run_70_106_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_106_2 : PLift (rest 70 106 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_106_2 : rest 70 106 8 = true := vizMemCalc_run_70_106_2.down
theorem row_70_106 : Rows 70 106 107 := single (bind run_70_106_0 (bind run_70_106_1 run_70_106_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_14_0 : PLift (cut 71 14 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_14_0 : cut 71 14 0 12 = true := vizMemCalc_run_71_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_14_1 : PLift (rest 71 14 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_14_1 : rest 71 14 12 = true := vizMemCalc_run_71_14_1.down
theorem row_71_14 : Rows 71 14 15 := single (bind run_71_14_0 run_71_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_0 : PLift (cut 71 36 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_0 : cut 71 36 0 6 = true := vizMemCalc_run_71_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_1 : PLift (cut 71 36 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_1 : cut 71 36 6 1 = true := vizMemCalc_run_71_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_2 : PLift (cut 71 36 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_2 : cut 71 36 7 6 = true := vizMemCalc_run_71_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_3 : PLift (cut 71 36 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_3 : cut 71 36 13 5 = true := vizMemCalc_run_71_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_4 : PLift (cut 71 36 18 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_4 : cut 71 36 18 1 = true := vizMemCalc_run_71_36_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_5 : PLift (cut 71 36 19 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_5 : cut 71 36 19 1 = true := vizMemCalc_run_71_36_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_6 : PLift (cut 71 36 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_6 : cut 71 36 20 6 = true := vizMemCalc_run_71_36_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_7 : PLift (cut 71 36 26 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_7 : cut 71 36 26 1 = true := vizMemCalc_run_71_36_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_8 : PLift (cut 71 36 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_36_8 : cut 71 36 27 7 = true := vizMemCalc_run_71_36_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_36_9 : PLift (rest 71 36 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_36_9 : rest 71 36 34 = true := vizMemCalc_run_71_36_9.down
theorem row_71_36 : Rows 71 36 37 := single (bind run_71_36_0 (bind run_71_36_1 (bind run_71_36_2 (bind run_71_36_3 (bind run_71_36_4 (bind run_71_36_5 (bind run_71_36_6 (bind run_71_36_7 (bind run_71_36_8 run_71_36_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_62_0 : PLift (cut 72 62 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_62_0 : cut 72 62 0 27 = true := vizMemCalc_run_72_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_62_1 : PLift (cut 72 62 27 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_62_1 : cut 72 62 27 16 = true := vizMemCalc_run_72_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_62_2 : PLift (rest 72 62 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_62_2 : rest 72 62 43 = true := vizMemCalc_run_72_62_2.down
theorem row_72_62 : Rows 72 62 63 := single (bind run_72_62_0 (bind run_72_62_1 run_72_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_100 : PLift (many 72 100 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_100 : many 72 100 3 = true := vizMemCalc_run_72_100.down
theorem row_72_100 : Rows 72 100 103 := block run_72_100

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_123_0 : PLift (cut 72 123 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_123_0 : cut 72 123 0 11 = true := vizMemCalc_run_72_123_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_123_1 : PLift (rest 72 123 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_123_1 : rest 72 123 11 = true := vizMemCalc_run_72_123_1.down
theorem row_72_123 : Rows 72 123 124 := single (bind run_72_123_0 run_72_123_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_37_0 : PLift (cut 73 37 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_37_0 : cut 73 37 0 23 = true := vizMemCalc_run_73_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_37_1 : PLift (rest 73 37 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_37_1 : rest 73 37 23 = true := vizMemCalc_run_73_37_1.down
theorem row_73_37 : Rows 73 37 38 := single (bind run_73_37_0 run_73_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_102 : PLift (many 73 102 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_102 : many 73 102 2 = true := vizMemCalc_run_73_102.down
theorem row_73_102 : Rows 73 102 104 := block run_73_102

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_105_0 : PLift (rest 74 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_105_0 : rest 74 105 0 = true := vizMemCalc_run_74_105_0.down
theorem row_74_105 : Rows 74 105 106 := single run_74_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_77_0 : PLift (rest 75 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_77_0 : rest 75 77 0 = true := vizMemCalc_run_75_77_0.down
theorem row_75_77 : Rows 75 77 78 := single run_75_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_35 : PLift (many 77 35 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_35 : many 77 35 10 = true := vizMemCalc_run_77_35.down
theorem row_77_35 : Rows 77 35 45 := block run_77_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_103_0 : PLift (rest 80 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_103_0 : rest 80 103 0 = true := vizMemCalc_run_80_103_0.down
theorem row_80_103 : Rows 80 103 104 := single run_80_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_36_0 : PLift (cut 81 36 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_36_0 : cut 81 36 0 16 = true := vizMemCalc_run_81_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_36_1 : PLift (cut 81 36 16 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_36_1 : cut 81 36 16 3 = true := vizMemCalc_run_81_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_36_2 : PLift (cut 81 36 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_36_2 : cut 81 36 19 8 = true := vizMemCalc_run_81_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_36_3 : PLift (rest 81 36 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_36_3 : rest 81 36 27 = true := vizMemCalc_run_81_36_3.down
theorem row_81_36 : Rows 81 36 37 := single (bind run_81_36_0 (bind run_81_36_1 (bind run_81_36_2 run_81_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_65_0 : PLift (rest 82 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_65_0 : rest 82 65 0 = true := vizMemCalc_run_82_65_0.down
theorem row_82_65 : Rows 82 65 66 := single run_82_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_68_0 : PLift (rest 82 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_68_0 : rest 82 68 0 = true := vizMemCalc_run_82_68_0.down
theorem row_82_68 : Rows 82 68 69 := single run_82_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_70 : PLift (many 82 70 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_82_70 : many 82 70 2 = true := vizMemCalc_run_82_70.down
theorem row_82_70 : Rows 82 70 72 := block run_82_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_33_0 : PLift (cut 84 33 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_33_0 : cut 84 33 0 28 = true := vizMemCalc_run_84_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_33_1 : PLift (rest 84 33 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_33_1 : rest 84 33 28 = true := vizMemCalc_run_84_33_1.down
theorem row_84_33 : Rows 84 33 34 := single (bind run_84_33_0 run_84_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_36_0 : PLift (cut 84 36 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_36_0 : cut 84 36 0 27 = true := vizMemCalc_run_84_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_36_1 : PLift (rest 84 36 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_36_1 : rest 84 36 27 = true := vizMemCalc_run_84_36_1.down
theorem row_84_36 : Rows 84 36 37 := single (bind run_84_36_0 run_84_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_38_0 : PLift (rest 86 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_38_0 : rest 86 38 0 = true := vizMemCalc_run_86_38_0.down
theorem row_86_38 : Rows 86 38 39 := single run_86_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_1_0 : PLift (rest 87 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_1_0 : rest 87 1 0 = true := vizMemCalc_run_87_1_0.down
theorem row_87_1 : Rows 87 1 2 := single run_87_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_48_0 : PLift (cut 88 48 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_48_0 : cut 88 48 0 20 = true := vizMemCalc_run_88_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_48_1 : PLift (cut 88 48 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_48_1 : cut 88 48 20 1 = true := vizMemCalc_run_88_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_48_2 : PLift (cut 88 48 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_48_2 : cut 88 48 21 3 = true := vizMemCalc_run_88_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_48_3 : PLift (cut 88 48 24 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_48_3 : cut 88 48 24 11 = true := vizMemCalc_run_88_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_48_4 : PLift (cut 88 48 35 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_48_4 : cut 88 48 35 3 = true := vizMemCalc_run_88_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_48_5 : PLift (rest 88 48 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_48_5 : rest 88 48 38 = true := vizMemCalc_run_88_48_5.down
theorem row_88_48 : Rows 88 48 49 := single (bind run_88_48_0 (bind run_88_48_1 (bind run_88_48_2 (bind run_88_48_3 (bind run_88_48_4 run_88_48_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_21_0 : PLift (cut 89 21 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_21_0 : cut 89 21 0 20 = true := vizMemCalc_run_89_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_21_1 : PLift (cut 89 21 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_21_1 : cut 89 21 20 3 = true := vizMemCalc_run_89_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_21_2 : PLift (cut 89 21 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_21_2 : cut 89 21 23 4 = true := vizMemCalc_run_89_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_21_3 : PLift (rest 89 21 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_21_3 : rest 89 21 27 = true := vizMemCalc_run_89_21_3.down
theorem row_89_21 : Rows 89 21 22 := single (bind run_89_21_0 (bind run_89_21_1 (bind run_89_21_2 run_89_21_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_68 : PLift (many 89 68 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_89_68 : many 89 68 3 = true := vizMemCalc_run_89_68.down
theorem row_89_68 : Rows 89 68 71 := block run_89_68

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_23_0 : PLift (cut 90 23 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_23_0 : cut 90 23 0 13 = true := vizMemCalc_run_90_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_23_1 : PLift (cut 90 23 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_23_1 : cut 90 23 13 10 = true := vizMemCalc_run_90_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_23_2 : PLift (cut 90 23 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_23_2 : cut 90 23 23 8 = true := vizMemCalc_run_90_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_23_3 : PLift (rest 90 23 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_23_3 : rest 90 23 31 = true := vizMemCalc_run_90_23_3.down
theorem row_90_23 : Rows 90 23 24 := single (bind run_90_23_0 (bind run_90_23_1 (bind run_90_23_2 run_90_23_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_43_0 : PLift (cut 90 43 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_43_0 : cut 90 43 0 13 = true := vizMemCalc_run_90_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_43_1 : PLift (cut 90 43 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_43_1 : cut 90 43 13 10 = true := vizMemCalc_run_90_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_43_2 : PLift (cut 90 43 23 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_43_2 : cut 90 43 23 7 = true := vizMemCalc_run_90_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_43_3 : PLift (cut 90 43 30 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_43_3 : cut 90 43 30 6 = true := vizMemCalc_run_90_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_43_4 : PLift (rest 90 43 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_43_4 : rest 90 43 36 = true := vizMemCalc_run_90_43_4.down
theorem row_90_43 : Rows 90 43 44 := single (bind run_90_43_0 (bind run_90_43_1 (bind run_90_43_2 (bind run_90_43_3 run_90_43_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_65_0 : PLift (cut 90 65 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_65_0 : cut 90 65 0 17 = true := vizMemCalc_run_90_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_65_1 : PLift (rest 90 65 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_65_1 : rest 90 65 17 = true := vizMemCalc_run_90_65_1.down
theorem row_90_65 : Rows 90 65 66 := single (bind run_90_65_0 run_90_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_78_0 : PLift (rest 90 78 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_78_0 : rest 90 78 0 = true := vizMemCalc_run_90_78_0.down
theorem row_90_78 : Rows 90 78 79 := single run_90_78_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_54_0 : PLift (rest 97 54 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_54_0 : rest 97 54 0 = true := vizMemCalc_run_97_54_0.down
theorem row_97_54 : Rows 97 54 55 := single run_97_54_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_57_0 : PLift (cut 97 57 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_57_0 : cut 97 57 0 22 = true := vizMemCalc_run_97_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_57_1 : PLift (rest 97 57 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_57_1 : rest 97 57 22 = true := vizMemCalc_run_97_57_1.down
theorem row_97_57 : Rows 97 57 58 := single (bind run_97_57_0 run_97_57_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_45_0 : PLift (cut 98 45 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_45_0 : cut 98 45 0 8 = true := vizMemCalc_run_98_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_45_1 : PLift (cut 98 45 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_45_1 : cut 98 45 8 1 = true := vizMemCalc_run_98_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_45_2 : PLift (cut 98 45 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_45_2 : cut 98 45 9 7 = true := vizMemCalc_run_98_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_45_3 : PLift (cut 98 45 16 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_45_3 : cut 98 45 16 20 = true := vizMemCalc_run_98_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_45_4 : PLift (rest 98 45 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_45_4 : rest 98 45 36 = true := vizMemCalc_run_98_45_4.down
theorem row_98_45 : Rows 98 45 46 := single (bind run_98_45_0 (bind run_98_45_1 (bind run_98_45_2 (bind run_98_45_3 run_98_45_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_70_0 : PLift (cut 98 70 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_70_0 : cut 98 70 0 14 = true := vizMemCalc_run_98_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_70_1 : PLift (rest 98 70 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_70_1 : rest 98 70 14 = true := vizMemCalc_run_98_70_1.down
theorem row_98_70 : Rows 98 70 71 := single (bind run_98_70_0 run_98_70_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_5_0 : PLift (rest 100 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_5_0 : rest 100 5 0 = true := vizMemCalc_run_100_5_0.down
theorem row_100_5 : Rows 100 5 6 := single run_100_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_18_0 : PLift (cut 100 18 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_18_0 : cut 100 18 0 13 = true := vizMemCalc_run_100_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_18_1 : PLift (rest 100 18 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_18_1 : rest 100 18 13 = true := vizMemCalc_run_100_18_1.down
theorem row_100_18 : Rows 100 18 19 := single (bind run_100_18_0 run_100_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_53_0 : PLift (cut 101 53 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_53_0 : cut 101 53 0 13 = true := vizMemCalc_run_101_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_53_1 : PLift (rest 101 53 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_53_1 : rest 101 53 13 = true := vizMemCalc_run_101_53_1.down
theorem row_101_53 : Rows 101 53 54 := single (bind run_101_53_0 run_101_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_5_0 : PLift (rest 102 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_5_0 : rest 102 5 0 = true := vizMemCalc_run_102_5_0.down
theorem row_102_5 : Rows 102 5 6 := single run_102_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_48_0 : PLift (cut 103 48 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_48_0 : cut 103 48 0 22 = true := vizMemCalc_run_103_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_48_1 : PLift (rest 103 48 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_48_1 : rest 103 48 22 = true := vizMemCalc_run_103_48_1.down
theorem row_103_48 : Rows 103 48 49 := single (bind run_103_48_0 run_103_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_80_0 : PLift (cut 103 80 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_80_0 : cut 103 80 0 8 = true := vizMemCalc_run_103_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_80_1 : PLift (cut 103 80 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_80_1 : cut 103 80 8 7 = true := vizMemCalc_run_103_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_80_2 : PLift (rest 103 80 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_80_2 : rest 103 80 15 = true := vizMemCalc_run_103_80_2.down
theorem row_103_80 : Rows 103 80 81 := single (bind run_103_80_0 (bind run_103_80_1 run_103_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_14_0 : PLift (cut 105 14 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_14_0 : cut 105 14 0 24 = true := vizMemCalc_run_105_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_14_1 : PLift (rest 105 14 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_14_1 : rest 105 14 24 = true := vizMemCalc_run_105_14_1.down
theorem row_105_14 : Rows 105 14 15 := single (bind run_105_14_0 run_105_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_47_0 : PLift (cut 105 47 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_47_0 : cut 105 47 0 12 = true := vizMemCalc_run_105_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_47_1 : PLift (cut 105 47 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_47_1 : cut 105 47 12 9 = true := vizMemCalc_run_105_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_47_2 : PLift (cut 105 47 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_47_2 : cut 105 47 21 7 = true := vizMemCalc_run_105_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_47_3 : PLift (cut 105 47 28 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_47_3 : cut 105 47 28 9 = true := vizMemCalc_run_105_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_47_4 : PLift (rest 105 47 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_47_4 : rest 105 47 37 = true := vizMemCalc_run_105_47_4.down
theorem row_105_47 : Rows 105 47 48 := single (bind run_105_47_0 (bind run_105_47_1 (bind run_105_47_2 (bind run_105_47_3 run_105_47_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_104_0 : PLift (rest 105 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_104_0 : rest 105 104 0 = true := vizMemCalc_run_105_104_0.down
theorem row_105_104 : Rows 105 104 105 := single run_105_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_10 : PLift (many 107 10 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_10 : many 107 10 4 = true := vizMemCalc_run_107_10.down
theorem row_107_10 : Rows 107 10 14 := block run_107_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_14 : PLift (many 107 14 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_14 : many 107 14 2 = true := vizMemCalc_run_107_14.down
theorem row_107_14 : Rows 107 14 16 := block run_107_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_111_24 : PLift (many 111 24 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_111_24 : many 111 24 8 = true := vizMemCalc_run_111_24.down
theorem row_111_24 : Rows 111 24 32 := block run_111_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_21_0 : PLift (cut 118 21 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_21_0 : cut 118 21 0 23 = true := vizMemCalc_run_118_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_21_1 : PLift (rest 118 21 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_21_1 : rest 118 21 23 = true := vizMemCalc_run_118_21_1.down
theorem row_118_21 : Rows 118 21 22 := single (bind run_118_21_0 run_118_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_55_0 : PLift (cut 118 55 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_55_0 : cut 118 55 0 19 = true := vizMemCalc_run_118_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_55_1 : PLift (cut 118 55 19 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_55_1 : cut 118 55 19 11 = true := vizMemCalc_run_118_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_55_2 : PLift (rest 118 55 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_55_2 : rest 118 55 30 = true := vizMemCalc_run_118_55_2.down
theorem row_118_55 : Rows 118 55 56 := single (bind run_118_55_0 (bind run_118_55_1 run_118_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_87_0 : PLift (cut 118 87 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_87_0 : cut 118 87 0 16 = true := vizMemCalc_run_118_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_87_1 : PLift (cut 118 87 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_87_1 : cut 118 87 16 4 = true := vizMemCalc_run_118_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_87_2 : PLift (rest 118 87 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_87_2 : rest 118 87 20 = true := vizMemCalc_run_118_87_2.down
theorem row_118_87 : Rows 118 87 88 := single (bind run_118_87_0 (bind run_118_87_1 run_118_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_80_0 : PLift (cut 122 80 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_80_0 : cut 122 80 0 7 = true := vizMemCalc_run_122_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_80_1 : PLift (rest 122 80 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_80_1 : rest 122 80 7 = true := vizMemCalc_run_122_80_1.down
theorem row_122_80 : Rows 122 80 81 := single (bind run_122_80_0 run_122_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_37_0 : PLift (cut 125 37 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_37_0 : cut 125 37 0 9 = true := vizMemCalc_run_125_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_37_1 : PLift (cut 125 37 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_37_1 : cut 125 37 9 5 = true := vizMemCalc_run_125_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_37_2 : PLift (cut 125 37 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_37_2 : cut 125 37 14 6 = true := vizMemCalc_run_125_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_37_3 : PLift (cut 125 37 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_37_3 : cut 125 37 20 5 = true := vizMemCalc_run_125_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_37_4 : PLift (cut 125 37 25 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_37_4 : cut 125 37 25 3 = true := vizMemCalc_run_125_37_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_37_5 : PLift (cut 125 37 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_37_5 : cut 125 37 28 4 = true := vizMemCalc_run_125_37_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_37_6 : PLift (rest 125 37 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_37_6 : rest 125 37 32 = true := vizMemCalc_run_125_37_6.down
theorem row_125_37 : Rows 125 37 38 := single (bind run_125_37_0 (bind run_125_37_1 (bind run_125_37_2 (bind run_125_37_3 (bind run_125_37_4 (bind run_125_37_5 run_125_37_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_54_0 : PLift (cut 125 54 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_54_0 : cut 125 54 0 29 = true := vizMemCalc_run_125_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_54_1 : PLift (rest 125 54 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_54_1 : rest 125 54 29 = true := vizMemCalc_run_125_54_1.down
theorem row_125_54 : Rows 125 54 55 := single (bind run_125_54_0 run_125_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_5_0 : PLift (cut 126 5 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_5_0 : cut 126 5 0 4 = true := vizMemCalc_run_126_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_5_1 : PLift (cut 126 5 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_5_1 : cut 126 5 4 2 = true := vizMemCalc_run_126_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_5_2 : PLift (rest 126 5 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_5_2 : rest 126 5 6 = true := vizMemCalc_run_126_5_2.down
theorem row_126_5 : Rows 126 5 6 := single (bind run_126_5_0 (bind run_126_5_1 run_126_5_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_15_0 : PLift (cut 127 15 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_15_0 : cut 127 15 0 5 = true := vizMemCalc_run_127_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_15_1 : PLift (cut 127 15 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_15_1 : cut 127 15 5 6 = true := vizMemCalc_run_127_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_15_2 : PLift (rest 127 15 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_15_2 : rest 127 15 11 = true := vizMemCalc_run_127_15_2.down
theorem row_127_15 : Rows 127 15 16 := single (bind run_127_15_0 (bind run_127_15_1 run_127_15_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_24_0 : PLift (cut 127 24 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_24_0 : cut 127 24 0 10 = true := vizMemCalc_run_127_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_24_1 : PLift (cut 127 24 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_24_1 : cut 127 24 10 12 = true := vizMemCalc_run_127_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_24_2 : PLift (rest 127 24 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_24_2 : rest 127 24 22 = true := vizMemCalc_run_127_24_2.down
theorem row_127_24 : Rows 127 24 25 := single (bind run_127_24_0 (bind run_127_24_1 run_127_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_42_0 : PLift (cut 127 42 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_42_0 : cut 127 42 0 13 = true := vizMemCalc_run_127_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_42_1 : PLift (rest 127 42 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_42_1 : rest 127 42 13 = true := vizMemCalc_run_127_42_1.down
theorem row_127_42 : Rows 127 42 43 := single (bind run_127_42_0 run_127_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_107_0 : PLift (cut 129 107 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_107_0 : cut 129 107 0 4 = true := vizMemCalc_run_129_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_107_1 : PLift (cut 129 107 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_107_1 : cut 129 107 4 5 = true := vizMemCalc_run_129_107_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_107_2 : PLift (rest 129 107 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_107_2 : rest 129 107 9 = true := vizMemCalc_run_129_107_2.down
theorem row_129_107 : Rows 129 107 108 := single (bind run_129_107_0 (bind run_129_107_1 run_129_107_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_11_0 : PLift (rest 130 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_11_0 : rest 130 11 0 = true := vizMemCalc_run_130_11_0.down
theorem row_130_11 : Rows 130 11 12 := single run_130_11_0


end KTen.SupportBatch
