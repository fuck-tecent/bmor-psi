import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_19_0 : PLift (cut 23 19 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_19_0 : cut 23 19 0 29 = true := vizMemCalc_run_23_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_19_1 : PLift (rest 23 19 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_19_1 : rest 23 19 29 = true := vizMemCalc_run_23_19_1.down
theorem row_23_19 : Rows 23 19 20 := single (bind run_23_19_0 run_23_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_18_0 : PLift (cut 26 18 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_18_0 : cut 26 18 0 18 = true := vizMemCalc_run_26_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_18_1 : PLift (cut 26 18 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_18_1 : cut 26 18 18 11 = true := vizMemCalc_run_26_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_18_2 : PLift (rest 26 18 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_18_2 : rest 26 18 29 = true := vizMemCalc_run_26_18_2.down
theorem row_26_18 : Rows 26 18 19 := single (bind run_26_18_0 (bind run_26_18_1 run_26_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_29 : PLift (many 27 29 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_29 : many 27 29 2 = true := vizMemCalc_run_27_29.down
theorem row_27_29 : Rows 27 29 31 := block run_27_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_19_0 : PLift (cut 28 19 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_19_0 : cut 28 19 0 14 = true := vizMemCalc_run_28_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_19_1 : PLift (cut 28 19 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_19_1 : cut 28 19 14 6 = true := vizMemCalc_run_28_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_19_2 : PLift (cut 28 19 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_19_2 : cut 28 19 20 14 = true := vizMemCalc_run_28_19_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_19_3 : PLift (rest 28 19 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_19_3 : rest 28 19 34 = true := vizMemCalc_run_28_19_3.down
theorem row_28_19 : Rows 28 19 20 := single (bind run_28_19_0 (bind run_28_19_1 (bind run_28_19_2 run_28_19_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_104_0 : PLift (rest 46 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_104_0 : rest 46 104 0 = true := vizMemCalc_run_46_104_0.down
theorem row_46_104 : Rows 46 104 105 := single run_46_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_70_0 : PLift (rest 48 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_70_0 : rest 48 70 0 = true := vizMemCalc_run_48_70_0.down
theorem row_48_70 : Rows 48 70 71 := single run_48_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_38_0 : PLift (cut 49 38 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_38_0 : cut 49 38 0 16 = true := vizMemCalc_run_49_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_38_1 : PLift (cut 49 38 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_38_1 : cut 49 38 16 4 = true := vizMemCalc_run_49_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_38_2 : PLift (rest 49 38 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_38_2 : rest 49 38 20 = true := vizMemCalc_run_49_38_2.down
theorem row_49_38 : Rows 49 38 39 := single (bind run_49_38_0 (bind run_49_38_1 run_49_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_118_0 : PLift (cut 50 118 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_118_0 : cut 50 118 0 9 = true := vizMemCalc_run_50_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_118_1 : PLift (rest 50 118 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_118_1 : rest 50 118 9 = true := vizMemCalc_run_50_118_1.down
theorem row_50_118 : Rows 50 118 119 := single (bind run_50_118_0 run_50_118_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_2_0 : PLift (cut 52 2 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_2_0 : cut 52 2 0 11 = true := vizMemCalc_run_52_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_2_1 : PLift (cut 52 2 11 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_2_1 : cut 52 2 11 17 = true := vizMemCalc_run_52_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_2_2 : PLift (rest 52 2 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_2_2 : rest 52 2 28 = true := vizMemCalc_run_52_2_2.down
theorem row_52_2 : Rows 52 2 3 := single (bind run_52_2_0 (bind run_52_2_1 run_52_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_115_0 : PLift (rest 52 115 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_115_0 : rest 52 115 0 = true := vizMemCalc_run_52_115_0.down
theorem row_52_115 : Rows 52 115 116 := single run_52_115_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_122_0 : PLift (cut 52 122 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_122_0 : cut 52 122 0 7 = true := vizMemCalc_run_52_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_122_1 : PLift (rest 52 122 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_122_1 : rest 52 122 7 = true := vizMemCalc_run_52_122_1.down
theorem row_52_122 : Rows 52 122 123 := single (bind run_52_122_0 run_52_122_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_42_0 : PLift (cut 55 42 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_42_0 : cut 55 42 0 17 = true := vizMemCalc_run_55_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_42_1 : PLift (cut 55 42 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_42_1 : cut 55 42 17 3 = true := vizMemCalc_run_55_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_42_2 : PLift (cut 55 42 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_42_2 : cut 55 42 20 5 = true := vizMemCalc_run_55_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_42_3 : PLift (cut 55 42 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_42_3 : cut 55 42 25 4 = true := vizMemCalc_run_55_42_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_42_4 : PLift (cut 55 42 29 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_42_4 : cut 55 42 29 4 = true := vizMemCalc_run_55_42_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_42_5 : PLift (rest 55 42 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_42_5 : rest 55 42 33 = true := vizMemCalc_run_55_42_5.down
theorem row_55_42 : Rows 55 42 43 := single (bind run_55_42_0 (bind run_55_42_1 (bind run_55_42_2 (bind run_55_42_3 (bind run_55_42_4 run_55_42_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_103 : PLift (many 55 103 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_103 : many 55 103 2 = true := vizMemCalc_run_55_103.down
theorem row_55_103 : Rows 55 103 105 := block run_55_103

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_61_0 : PLift (cut 58 61 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_61_0 : cut 58 61 0 19 = true := vizMemCalc_run_58_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_61_1 : PLift (rest 58 61 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_61_1 : rest 58 61 19 = true := vizMemCalc_run_58_61_1.down
theorem row_58_61 : Rows 58 61 62 := single (bind run_58_61_0 run_58_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_74_0 : PLift (cut 58 74 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_74_0 : cut 58 74 0 15 = true := vizMemCalc_run_58_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_74_1 : PLift (rest 58 74 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_74_1 : rest 58 74 15 = true := vizMemCalc_run_58_74_1.down
theorem row_58_74 : Rows 58 74 75 := single (bind run_58_74_0 run_58_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_105 : PLift (many 58 105 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_58_105 : many 58 105 2 = true := vizMemCalc_run_58_105.down
theorem row_58_105 : Rows 58 105 107 := block run_58_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_26 : PLift (many 62 26 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_26 : many 62 26 3 = true := vizMemCalc_run_62_26.down
theorem row_62_26 : Rows 62 26 29 := block run_62_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_37_0 : PLift (cut 66 37 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_66_37_0 : cut 66 37 0 7 = true := vizMemCalc_run_66_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_37_1 : PLift (rest 66 37 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_37_1 : rest 66 37 7 = true := vizMemCalc_run_66_37_1.down
theorem row_66_37 : Rows 66 37 38 := single (bind run_66_37_0 run_66_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_17 : PLift (many 68 17 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_17 : many 68 17 2 = true := vizMemCalc_run_68_17.down
theorem row_68_17 : Rows 68 17 19 := block run_68_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_2_0 : PLift (rest 71 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_2_0 : rest 71 2 0 = true := vizMemCalc_run_71_2_0.down
theorem row_71_2 : Rows 71 2 3 := single run_71_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_30_0 : PLift (cut 71 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_30_0 : cut 71 30 0 19 = true := vizMemCalc_run_71_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_30_1 : PLift (rest 71 30 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_30_1 : rest 71 30 19 = true := vizMemCalc_run_71_30_1.down
theorem row_71_30 : Rows 71 30 31 := single (bind run_71_30_0 run_71_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_84_0 : PLift (cut 71 84 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_84_0 : cut 71 84 0 8 = true := vizMemCalc_run_71_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_84_1 : PLift (cut 71 84 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_84_1 : cut 71 84 8 9 = true := vizMemCalc_run_71_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_84_2 : PLift (cut 71 84 17 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_84_2 : cut 71 84 17 4 = true := vizMemCalc_run_71_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_84_3 : PLift (rest 71 84 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_84_3 : rest 71 84 21 = true := vizMemCalc_run_71_84_3.down
theorem row_71_84 : Rows 71 84 85 := single (bind run_71_84_0 (bind run_71_84_1 (bind run_71_84_2 run_71_84_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_80_0 : PLift (cut 73 80 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_80_0 : cut 73 80 0 10 = true := vizMemCalc_run_73_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_80_1 : PLift (cut 73 80 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_80_1 : cut 73 80 10 11 = true := vizMemCalc_run_73_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_80_2 : PLift (rest 73 80 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_80_2 : rest 73 80 21 = true := vizMemCalc_run_73_80_2.down
theorem row_73_80 : Rows 73 80 81 := single (bind run_73_80_0 (bind run_73_80_1 run_73_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_67 : PLift (many 75 67 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_67 : many 75 67 2 = true := vizMemCalc_run_75_67.down
theorem row_75_67 : Rows 75 67 69 := block run_75_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_0_0 : PLift (cut 76 0 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_0_0 : cut 76 0 0 37 = true := vizMemCalc_run_76_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_0_1 : PLift (rest 76 0 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_0_1 : rest 76 0 37 = true := vizMemCalc_run_76_0_1.down
theorem row_76_0 : Rows 76 0 1 := single (bind run_76_0_0 run_76_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_36_0 : PLift (cut 76 36 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_36_0 : cut 76 36 0 16 = true := vizMemCalc_run_76_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_36_1 : PLift (cut 76 36 16 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_36_1 : cut 76 36 16 14 = true := vizMemCalc_run_76_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_36_2 : PLift (rest 76 36 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_36_2 : rest 76 36 30 = true := vizMemCalc_run_76_36_2.down
theorem row_76_36 : Rows 76 36 37 := single (bind run_76_36_0 (bind run_76_36_1 run_76_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_79_0 : PLift (cut 76 79 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_79_0 : cut 76 79 0 7 = true := vizMemCalc_run_76_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_79_1 : PLift (cut 76 79 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_79_1 : cut 76 79 7 5 = true := vizMemCalc_run_76_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_79_2 : PLift (cut 76 79 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_79_2 : cut 76 79 12 4 = true := vizMemCalc_run_76_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_79_3 : PLift (cut 76 79 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_79_3 : cut 76 79 16 4 = true := vizMemCalc_run_76_79_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_79_4 : PLift (rest 76 79 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_79_4 : rest 76 79 20 = true := vizMemCalc_run_76_79_4.down
theorem row_76_79 : Rows 76 79 80 := single (bind run_76_79_0 (bind run_76_79_1 (bind run_76_79_2 (bind run_76_79_3 run_76_79_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_119_0 : PLift (cut 76 119 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_119_0 : cut 76 119 0 5 = true := vizMemCalc_run_76_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_119_1 : PLift (cut 76 119 5 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_119_1 : cut 76 119 5 7 = true := vizMemCalc_run_76_119_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_119_2 : PLift (rest 76 119 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_119_2 : rest 76 119 12 = true := vizMemCalc_run_76_119_2.down
theorem row_76_119 : Rows 76 119 120 := single (bind run_76_119_0 (bind run_76_119_1 run_76_119_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_123_0 : PLift (cut 76 123 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_123_0 : cut 76 123 0 7 = true := vizMemCalc_run_76_123_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_123_1 : PLift (rest 76 123 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_123_1 : rest 76 123 7 = true := vizMemCalc_run_76_123_1.down
theorem row_76_123 : Rows 76 123 124 := single (bind run_76_123_0 run_76_123_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_136_0 : PLift (cut 76 136 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_136_0 : cut 76 136 0 13 = true := vizMemCalc_run_76_136_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_136_1 : PLift (rest 76 136 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_136_1 : rest 76 136 13 = true := vizMemCalc_run_76_136_1.down
theorem row_76_136 : Rows 76 136 137 := single (bind run_76_136_0 run_76_136_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_55_0 : PLift (cut 80 55 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_55_0 : cut 80 55 0 28 = true := vizMemCalc_run_80_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_55_1 : PLift (rest 80 55 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_55_1 : rest 80 55 28 = true := vizMemCalc_run_80_55_1.down
theorem row_80_55 : Rows 80 55 56 := single (bind run_80_55_0 run_80_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_60_0 : PLift (cut 80 60 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_60_0 : cut 80 60 0 11 = true := vizMemCalc_run_80_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_60_1 : PLift (cut 80 60 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_60_1 : cut 80 60 11 7 = true := vizMemCalc_run_80_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_60_2 : PLift (cut 80 60 18 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_60_2 : cut 80 60 18 14 = true := vizMemCalc_run_80_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_60_3 : PLift (rest 80 60 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_60_3 : rest 80 60 32 = true := vizMemCalc_run_80_60_3.down
theorem row_80_60 : Rows 80 60 61 := single (bind run_80_60_0 (bind run_80_60_1 (bind run_80_60_2 run_80_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_67 : PLift (many 80 67 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_67 : many 80 67 2 = true := vizMemCalc_run_80_67.down
theorem row_80_67 : Rows 80 67 69 := block run_80_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_25_0 : PLift (rest 81 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_25_0 : rest 81 25 0 = true := vizMemCalc_run_81_25_0.down
theorem row_81_25 : Rows 81 25 26 := single run_81_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_38_0 : PLift (cut 81 38 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_38_0 : cut 81 38 0 23 = true := vizMemCalc_run_81_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_38_1 : PLift (rest 81 38 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_38_1 : rest 81 38 23 = true := vizMemCalc_run_81_38_1.down
theorem row_81_38 : Rows 81 38 39 := single (bind run_81_38_0 run_81_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_76_0 : PLift (rest 81 76 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_76_0 : rest 81 76 0 = true := vizMemCalc_run_81_76_0.down
theorem row_81_76 : Rows 81 76 77 := single run_81_76_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_13_0 : PLift (cut 82 13 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_13_0 : cut 82 13 0 8 = true := vizMemCalc_run_82_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_13_1 : PLift (cut 82 13 8 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_13_1 : cut 82 13 8 14 = true := vizMemCalc_run_82_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_13_2 : PLift (cut 82 13 22 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_13_2 : cut 82 13 22 2 = true := vizMemCalc_run_82_13_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_13_3 : PLift (rest 82 13 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_13_3 : rest 82 13 24 = true := vizMemCalc_run_82_13_3.down
theorem row_82_13 : Rows 82 13 14 := single (bind run_82_13_0 (bind run_82_13_1 (bind run_82_13_2 run_82_13_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_19_0 : PLift (cut 82 19 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_19_0 : cut 82 19 0 21 = true := vizMemCalc_run_82_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_19_1 : PLift (rest 82 19 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_19_1 : rest 82 19 21 = true := vizMemCalc_run_82_19_1.down
theorem row_82_19 : Rows 82 19 20 := single (bind run_82_19_0 run_82_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_20_0 : PLift (rest 82 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_20_0 : rest 82 20 0 = true := vizMemCalc_run_82_20_0.down
theorem row_82_20 : Rows 82 20 21 := single run_82_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_0 : PLift (cut 84 78 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_0 : cut 84 78 0 6 = true := vizMemCalc_run_84_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_1 : PLift (cut 84 78 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_1 : cut 84 78 6 3 = true := vizMemCalc_run_84_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_2 : PLift (cut 84 78 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_2 : cut 84 78 9 1 = true := vizMemCalc_run_84_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_3 : PLift (cut 84 78 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_3 : cut 84 78 10 3 = true := vizMemCalc_run_84_78_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_4 : PLift (cut 84 78 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_4 : cut 84 78 13 5 = true := vizMemCalc_run_84_78_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_5 : PLift (cut 84 78 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_5 : cut 84 78 18 5 = true := vizMemCalc_run_84_78_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_6 : PLift (cut 84 78 23 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_6 : cut 84 78 23 2 = true := vizMemCalc_run_84_78_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_7 : PLift (cut 84 78 25 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_7 : cut 84 78 25 2 = true := vizMemCalc_run_84_78_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_8 : PLift (cut 84 78 27 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_8 : cut 84 78 27 3 = true := vizMemCalc_run_84_78_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_9 : PLift (cut 84 78 30 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_9 : cut 84 78 30 1 = true := vizMemCalc_run_84_78_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_10 : PLift (cut 84 78 31 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_78_10 : cut 84 78 31 2 = true := vizMemCalc_run_84_78_10.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_78_11 : PLift (rest 84 78 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_78_11 : rest 84 78 33 = true := vizMemCalc_run_84_78_11.down
theorem row_84_78 : Rows 84 78 79 := single (bind run_84_78_0 (bind run_84_78_1 (bind run_84_78_2 (bind run_84_78_3 (bind run_84_78_4 (bind run_84_78_5 (bind run_84_78_6 (bind run_84_78_7 (bind run_84_78_8 (bind run_84_78_9 (bind run_84_78_10 run_84_78_11)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_21_0 : PLift (cut 85 21 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_21_0 : cut 85 21 0 14 = true := vizMemCalc_run_85_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_21_1 : PLift (rest 85 21 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_21_1 : rest 85 21 14 = true := vizMemCalc_run_85_21_1.down
theorem row_85_21 : Rows 85 21 22 := single (bind run_85_21_0 run_85_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_34_0 : PLift (rest 85 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_34_0 : rest 85 34 0 = true := vizMemCalc_run_85_34_0.down
theorem row_85_34 : Rows 85 34 35 := single run_85_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_79_0 : PLift (cut 86 79 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_79_0 : cut 86 79 0 3 = true := vizMemCalc_run_86_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_79_1 : PLift (rest 86 79 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_79_1 : rest 86 79 3 = true := vizMemCalc_run_86_79_1.down
theorem row_86_79 : Rows 86 79 80 := single (bind run_86_79_0 run_86_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_63_0 : PLift (cut 87 63 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_63_0 : cut 87 63 0 17 = true := vizMemCalc_run_87_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_63_1 : PLift (rest 87 63 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_63_1 : rest 87 63 17 = true := vizMemCalc_run_87_63_1.down
theorem row_87_63 : Rows 87 63 64 := single (bind run_87_63_0 run_87_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_74 : PLift (many 87 74 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_87_74 : many 87 74 2 = true := vizMemCalc_run_87_74.down
theorem row_87_74 : Rows 87 74 76 := block run_87_74

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_96_0 : PLift (rest 87 96 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_96_0 : rest 87 96 0 = true := vizMemCalc_run_87_96_0.down
theorem row_87_96 : Rows 87 96 97 := single run_87_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_59_0 : PLift (cut 88 59 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_59_0 : cut 88 59 0 17 = true := vizMemCalc_run_88_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_59_1 : PLift (cut 88 59 17 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_59_1 : cut 88 59 17 8 = true := vizMemCalc_run_88_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_59_2 : PLift (cut 88 59 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_59_2 : cut 88 59 25 8 = true := vizMemCalc_run_88_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_59_3 : PLift (rest 88 59 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_59_3 : rest 88 59 33 = true := vizMemCalc_run_88_59_3.down
theorem row_88_59 : Rows 88 59 60 := single (bind run_88_59_0 (bind run_88_59_1 (bind run_88_59_2 run_88_59_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_69_0 : PLift (cut 88 69 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_69_0 : cut 88 69 0 12 = true := vizMemCalc_run_88_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_69_1 : PLift (rest 88 69 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_69_1 : rest 88 69 12 = true := vizMemCalc_run_88_69_1.down
theorem row_88_69 : Rows 88 69 70 := single (bind run_88_69_0 run_88_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_93_0 : PLift (rest 88 93 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_93_0 : rest 88 93 0 = true := vizMemCalc_run_88_93_0.down
theorem row_88_93 : Rows 88 93 94 := single run_88_93_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_3_0 : PLift (rest 89 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_3_0 : rest 89 3 0 = true := vizMemCalc_run_89_3_0.down
theorem row_89_3 : Rows 89 3 4 := single run_89_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_66_0 : PLift (rest 89 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_66_0 : rest 89 66 0 = true := vizMemCalc_run_89_66_0.down
theorem row_89_66 : Rows 89 66 67 := single run_89_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_34_0 : PLift (cut 90 34 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_34_0 : cut 90 34 0 20 = true := vizMemCalc_run_90_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_34_1 : PLift (cut 90 34 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_34_1 : cut 90 34 20 13 = true := vizMemCalc_run_90_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_34_2 : PLift (rest 90 34 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_34_2 : rest 90 34 33 = true := vizMemCalc_run_90_34_2.down
theorem row_90_34 : Rows 90 34 35 := single (bind run_90_34_0 (bind run_90_34_1 run_90_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_81_0 : PLift (cut 90 81 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_81_0 : cut 90 81 0 8 = true := vizMemCalc_run_90_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_81_1 : PLift (cut 90 81 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_81_1 : cut 90 81 8 7 = true := vizMemCalc_run_90_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_81_2 : PLift (cut 90 81 15 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_81_2 : cut 90 81 15 11 = true := vizMemCalc_run_90_81_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_81_3 : PLift (rest 90 81 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_81_3 : rest 90 81 26 = true := vizMemCalc_run_90_81_3.down
theorem row_90_81 : Rows 90 81 82 := single (bind run_90_81_0 (bind run_90_81_1 (bind run_90_81_2 run_90_81_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_98 : PLift (many 97 98 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_98 : many 97 98 3 = true := vizMemCalc_run_97_98.down
theorem row_97_98 : Rows 97 98 101 := block run_97_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_15_0 : PLift (rest 98 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_15_0 : rest 98 15 0 = true := vizMemCalc_run_98_15_0.down
theorem row_98_15 : Rows 98 15 16 := single run_98_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_36_0 : PLift (cut 98 36 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_36_0 : cut 98 36 0 25 = true := vizMemCalc_run_98_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_36_1 : PLift (cut 98 36 25 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_36_1 : cut 98 36 25 6 = true := vizMemCalc_run_98_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_36_2 : PLift (rest 98 36 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_36_2 : rest 98 36 31 = true := vizMemCalc_run_98_36_2.down
theorem row_98_36 : Rows 98 36 37 := single (bind run_98_36_0 (bind run_98_36_1 run_98_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_53_0 : PLift (cut 98 53 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_53_0 : cut 98 53 0 11 = true := vizMemCalc_run_98_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_53_1 : PLift (cut 98 53 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_53_1 : cut 98 53 11 8 = true := vizMemCalc_run_98_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_53_2 : PLift (cut 98 53 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_53_2 : cut 98 53 19 5 = true := vizMemCalc_run_98_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_53_3 : PLift (rest 98 53 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_53_3 : rest 98 53 24 = true := vizMemCalc_run_98_53_3.down
theorem row_98_53 : Rows 98 53 54 := single (bind run_98_53_0 (bind run_98_53_1 (bind run_98_53_2 run_98_53_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_88_0 : PLift (cut 98 88 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_88_0 : cut 98 88 0 7 = true := vizMemCalc_run_98_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_88_1 : PLift (cut 98 88 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_88_1 : cut 98 88 7 5 = true := vizMemCalc_run_98_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_88_2 : PLift (rest 98 88 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_88_2 : rest 98 88 12 = true := vizMemCalc_run_98_88_2.down
theorem row_98_88 : Rows 98 88 89 := single (bind run_98_88_0 (bind run_98_88_1 run_98_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_106_0 : PLift (rest 98 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_106_0 : rest 98 106 0 = true := vizMemCalc_run_98_106_0.down
theorem row_98_106 : Rows 98 106 107 := single run_98_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_21_0 : PLift (cut 101 21 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_21_0 : cut 101 21 0 5 = true := vizMemCalc_run_101_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_21_1 : PLift (rest 101 21 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_21_1 : rest 101 21 5 = true := vizMemCalc_run_101_21_1.down
theorem row_101_21 : Rows 101 21 22 := single (bind run_101_21_0 run_101_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_102_0 : PLift (rest 102 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_102_0 : rest 102 102 0 = true := vizMemCalc_run_102_102_0.down
theorem row_102_102 : Rows 102 102 103 := single run_102_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_66_0 : PLift (cut 105 66 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_66_0 : cut 105 66 0 4 = true := vizMemCalc_run_105_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_66_1 : PLift (cut 105 66 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_66_1 : cut 105 66 4 5 = true := vizMemCalc_run_105_66_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_66_2 : PLift (cut 105 66 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_66_2 : cut 105 66 9 6 = true := vizMemCalc_run_105_66_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_66_3 : PLift (rest 105 66 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_66_3 : rest 105 66 15 = true := vizMemCalc_run_105_66_3.down
theorem row_105_66 : Rows 105 66 67 := single (bind run_105_66_0 (bind run_105_66_1 (bind run_105_66_2 run_105_66_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_92_0 : PLift (cut 105 92 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_92_0 : cut 105 92 0 18 = true := vizMemCalc_run_105_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_92_1 : PLift (cut 105 92 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_92_1 : cut 105 92 18 8 = true := vizMemCalc_run_105_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_92_2 : PLift (rest 105 92 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_92_2 : rest 105 92 26 = true := vizMemCalc_run_105_92_2.down
theorem row_105_92 : Rows 105 92 93 := single (bind run_105_92_0 (bind run_105_92_1 run_105_92_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_54 : PLift (many 107 54 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_54 : many 107 54 5 = true := vizMemCalc_run_107_54.down
theorem row_107_54 : Rows 107 54 59 := block run_107_54

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_8 : PLift (many 109 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_8 : many 109 8 2 = true := vizMemCalc_run_109_8.down
theorem row_109_8 : Rows 109 8 10 := block run_109_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_112_17 : PLift (many 112 17 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_112_17 : many 112 17 8 = true := vizMemCalc_run_112_17.down
theorem row_112_17 : Rows 112 17 25 := block run_112_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_57_0 : PLift (cut 119 57 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_57_0 : cut 119 57 0 9 = true := vizMemCalc_run_119_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_57_1 : PLift (cut 119 57 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_57_1 : cut 119 57 9 12 = true := vizMemCalc_run_119_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_57_2 : PLift (cut 119 57 21 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_57_2 : cut 119 57 21 13 = true := vizMemCalc_run_119_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_57_3 : PLift (cut 119 57 34 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_57_3 : cut 119 57 34 4 = true := vizMemCalc_run_119_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_57_4 : PLift (cut 119 57 38 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_57_4 : cut 119 57 38 2 = true := vizMemCalc_run_119_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_57_5 : PLift (rest 119 57 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_57_5 : rest 119 57 40 = true := vizMemCalc_run_119_57_5.down
theorem row_119_57 : Rows 119 57 58 := single (bind run_119_57_0 (bind run_119_57_1 (bind run_119_57_2 (bind run_119_57_3 (bind run_119_57_4 run_119_57_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_13_0 : PLift (cut 121 13 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_13_0 : cut 121 13 0 7 = true := vizMemCalc_run_121_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_13_1 : PLift (rest 121 13 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_13_1 : rest 121 13 7 = true := vizMemCalc_run_121_13_1.down
theorem row_121_13 : Rows 121 13 14 := single (bind run_121_13_0 run_121_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_34_0 : PLift (cut 122 34 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_34_0 : cut 122 34 0 18 = true := vizMemCalc_run_122_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_34_1 : PLift (rest 122 34 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_34_1 : rest 122 34 18 = true := vizMemCalc_run_122_34_1.down
theorem row_122_34 : Rows 122 34 35 := single (bind run_122_34_0 run_122_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_38_0 : PLift (cut 122 38 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_38_0 : cut 122 38 0 10 = true := vizMemCalc_run_122_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_38_1 : PLift (cut 122 38 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_38_1 : cut 122 38 10 6 = true := vizMemCalc_run_122_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_38_2 : PLift (rest 122 38 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_38_2 : rest 122 38 16 = true := vizMemCalc_run_122_38_2.down
theorem row_122_38 : Rows 122 38 39 := single (bind run_122_38_0 (bind run_122_38_1 run_122_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_42_0 : PLift (rest 122 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_42_0 : rest 122 42 0 = true := vizMemCalc_run_122_42_0.down
theorem row_122_42 : Rows 122 42 43 := single run_122_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_72 : PLift (many 127 72 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_72 : many 127 72 2 = true := vizMemCalc_run_127_72.down
theorem row_127_72 : Rows 127 72 74 := block run_127_72

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_6 : PLift (many 128 6 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_6 : many 128 6 3 = true := vizMemCalc_run_128_6.down
theorem row_128_6 : Rows 128 6 9 := block run_128_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_38_0 : PLift (cut 128 38 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_38_0 : cut 128 38 0 16 = true := vizMemCalc_run_128_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_38_1 : PLift (rest 128 38 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_38_1 : rest 128 38 16 = true := vizMemCalc_run_128_38_1.down
theorem row_128_38 : Rows 128 38 39 := single (bind run_128_38_0 run_128_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_9_0 : PLift (cut 129 9 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_9_0 : cut 129 9 0 25 = true := vizMemCalc_run_129_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_9_1 : PLift (rest 129 9 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_9_1 : rest 129 9 25 = true := vizMemCalc_run_129_9_1.down
theorem row_129_9 : Rows 129 9 10 := single (bind run_129_9_0 run_129_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_47_0 : PLift (cut 129 47 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_47_0 : cut 129 47 0 38 = true := vizMemCalc_run_129_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_47_1 : PLift (rest 129 47 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_47_1 : rest 129 47 38 = true := vizMemCalc_run_129_47_1.down
theorem row_129_47 : Rows 129 47 48 := single (bind run_129_47_0 run_129_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_126_0 : PLift (rest 129 126 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_126_0 : rest 129 126 0 = true := vizMemCalc_run_129_126_0.down
theorem row_129_126 : Rows 129 126 127 := single run_129_126_0


end KTen.SupportBatch
