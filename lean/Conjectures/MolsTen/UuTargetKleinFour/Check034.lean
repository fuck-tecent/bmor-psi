import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_9_0 : PLift (cut 6 9 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_9_0 : cut 6 9 0 5 = true := vizMemCalc_run_6_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_9_1 : PLift (cut 6 9 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_9_1 : cut 6 9 5 1 = true := vizMemCalc_run_6_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_9_2 : PLift (rest 6 9 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_9_2 : rest 6 9 6 = true := vizMemCalc_run_6_9_2.down
theorem row_6_9 : Rows 6 9 10 := single (bind run_6_9_0 (bind run_6_9_1 run_6_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_3 : PLift (many 19 3 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_19_3 : many 19 3 5 = true := vizMemCalc_run_19_3.down
theorem row_19_3 : Rows 19 3 8 := block run_19_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_26_0 : PLift (rest 27 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_26_0 : rest 27 26 0 = true := vizMemCalc_run_27_26_0.down
theorem row_27_26 : Rows 27 26 27 := single run_27_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_52 : PLift (many 28 52 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_52 : many 28 52 4 = true := vizMemCalc_run_28_52.down
theorem row_28_52 : Rows 28 52 56 := block run_28_52

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_32_0 : PLift (many 32 0 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_32_0 : many 32 0 6 = true := vizMemCalc_run_32_0.down
theorem row_32_0 : Rows 32 0 6 := block run_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_3_0 : PLift (rest 37 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_3_0 : rest 37 3 0 = true := vizMemCalc_run_37_3_0.down
theorem row_37_3 : Rows 37 3 4 := single run_37_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_23_0 : PLift (cut 47 23 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_23_0 : cut 47 23 0 15 = true := vizMemCalc_run_47_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_23_1 : PLift (rest 47 23 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_23_1 : rest 47 23 15 = true := vizMemCalc_run_47_23_1.down
theorem row_47_23 : Rows 47 23 24 := single (bind run_47_23_0 run_47_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_75_0 : PLift (cut 47 75 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_75_0 : cut 47 75 0 15 = true := vizMemCalc_run_47_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_75_1 : PLift (rest 47 75 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_75_1 : rest 47 75 15 = true := vizMemCalc_run_47_75_1.down
theorem row_47_75 : Rows 47 75 76 := single (bind run_47_75_0 run_47_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_79_0 : PLift (cut 47 79 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_79_0 : cut 47 79 0 15 = true := vizMemCalc_run_47_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_79_1 : PLift (cut 47 79 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_79_1 : cut 47 79 15 4 = true := vizMemCalc_run_47_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_79_2 : PLift (rest 47 79 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_79_2 : rest 47 79 19 = true := vizMemCalc_run_47_79_2.down
theorem row_47_79 : Rows 47 79 80 := single (bind run_47_79_0 (bind run_47_79_1 run_47_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_105_0 : PLift (cut 47 105 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_105_0 : cut 47 105 0 7 = true := vizMemCalc_run_47_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_105_1 : PLift (cut 47 105 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_105_1 : cut 47 105 7 3 = true := vizMemCalc_run_47_105_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_105_2 : PLift (rest 47 105 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_105_2 : rest 47 105 10 = true := vizMemCalc_run_47_105_2.down
theorem row_47_105 : Rows 47 105 106 := single (bind run_47_105_0 (bind run_47_105_1 run_47_105_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_69_0 : PLift (rest 48 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_69_0 : rest 48 69 0 = true := vizMemCalc_run_48_69_0.down
theorem row_48_69 : Rows 48 69 70 := single run_48_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_97 : PLift (many 48 97 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_97 : many 48 97 3 = true := vizMemCalc_run_48_97.down
theorem row_48_97 : Rows 48 97 100 := block run_48_97

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_76_0 : PLift (cut 50 76 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_76_0 : cut 50 76 0 15 = true := vizMemCalc_run_50_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_76_1 : PLift (rest 50 76 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_76_1 : rest 50 76 15 = true := vizMemCalc_run_50_76_1.down
theorem row_50_76 : Rows 50 76 77 := single (bind run_50_76_0 run_50_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_89_0 : PLift (cut 50 89 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_89_0 : cut 50 89 0 9 = true := vizMemCalc_run_50_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_89_1 : PLift (rest 50 89 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_89_1 : rest 50 89 9 = true := vizMemCalc_run_50_89_1.down
theorem row_50_89 : Rows 50 89 90 := single (bind run_50_89_0 run_50_89_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_123_0 : PLift (rest 50 123 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_123_0 : rest 50 123 0 = true := vizMemCalc_run_50_123_0.down
theorem row_50_123 : Rows 50 123 124 := single run_50_123_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_16_0 : PLift (rest 51 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_16_0 : rest 51 16 0 = true := vizMemCalc_run_51_16_0.down
theorem row_51_16 : Rows 51 16 17 := single run_51_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_46_0 : PLift (cut 51 46 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_46_0 : cut 51 46 0 10 = true := vizMemCalc_run_51_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_46_1 : PLift (cut 51 46 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_46_1 : cut 51 46 10 12 = true := vizMemCalc_run_51_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_46_2 : PLift (cut 51 46 22 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_46_2 : cut 51 46 22 7 = true := vizMemCalc_run_51_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_46_3 : PLift (rest 51 46 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_46_3 : rest 51 46 29 = true := vizMemCalc_run_51_46_3.down
theorem row_51_46 : Rows 51 46 47 := single (bind run_51_46_0 (bind run_51_46_1 (bind run_51_46_2 run_51_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_110 : PLift (many 51 110 22 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_110 : many 51 110 22 = true := vizMemCalc_run_51_110.down
theorem row_51_110 : Rows 51 110 132 := block run_51_110

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_39_0 : PLift (cut 52 39 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_39_0 : cut 52 39 0 10 = true := vizMemCalc_run_52_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_39_1 : PLift (cut 52 39 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_39_1 : cut 52 39 10 7 = true := vizMemCalc_run_52_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_39_2 : PLift (cut 52 39 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_39_2 : cut 52 39 17 2 = true := vizMemCalc_run_52_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_39_3 : PLift (cut 52 39 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_39_3 : cut 52 39 19 8 = true := vizMemCalc_run_52_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_39_4 : PLift (cut 52 39 27 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_39_4 : cut 52 39 27 9 = true := vizMemCalc_run_52_39_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_39_5 : PLift (rest 52 39 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_39_5 : rest 52 39 36 = true := vizMemCalc_run_52_39_5.down
theorem row_52_39 : Rows 52 39 40 := single (bind run_52_39_0 (bind run_52_39_1 (bind run_52_39_2 (bind run_52_39_3 (bind run_52_39_4 run_52_39_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_64_0 : PLift (cut 54 64 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_64_0 : cut 54 64 0 12 = true := vizMemCalc_run_54_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_64_1 : PLift (rest 54 64 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_64_1 : rest 54 64 12 = true := vizMemCalc_run_54_64_1.down
theorem row_54_64 : Rows 54 64 65 := single (bind run_54_64_0 run_54_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_29_0 : PLift (cut 55 29 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_29_0 : cut 55 29 0 22 = true := vizMemCalc_run_55_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_29_1 : PLift (cut 55 29 22 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_29_1 : cut 55 29 22 13 = true := vizMemCalc_run_55_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_29_2 : PLift (rest 55 29 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_29_2 : rest 55 29 35 = true := vizMemCalc_run_55_29_2.down
theorem row_55_29 : Rows 55 29 30 := single (bind run_55_29_0 (bind run_55_29_1 run_55_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_10 : PLift (many 58 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_58_10 : many 58 10 2 = true := vizMemCalc_run_58_10.down
theorem row_58_10 : Rows 58 10 12 := block run_58_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_39_0 : PLift (cut 58 39 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_39_0 : cut 58 39 0 6 = true := vizMemCalc_run_58_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_39_1 : PLift (cut 58 39 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_39_1 : cut 58 39 6 4 = true := vizMemCalc_run_58_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_39_2 : PLift (cut 58 39 10 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_39_2 : cut 58 39 10 14 = true := vizMemCalc_run_58_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_39_3 : PLift (cut 58 39 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_39_3 : cut 58 39 24 5 = true := vizMemCalc_run_58_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_39_4 : PLift (rest 58 39 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_39_4 : rest 58 39 29 = true := vizMemCalc_run_58_39_4.down
theorem row_58_39 : Rows 58 39 40 := single (bind run_58_39_0 (bind run_58_39_1 (bind run_58_39_2 (bind run_58_39_3 run_58_39_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_27 : PLift (many 61 27 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_27 : many 61 27 3 = true := vizMemCalc_run_61_27.down
theorem row_61_27 : Rows 61 27 30 := block run_61_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_8_0 : PLift (rest 62 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_8_0 : rest 62 8 0 = true := vizMemCalc_run_62_8_0.down
theorem row_62_8 : Rows 62 8 9 := single run_62_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_5_0 : PLift (rest 67 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_5_0 : rest 67 5 0 = true := vizMemCalc_run_67_5_0.down
theorem row_67_5 : Rows 67 5 6 := single run_67_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_84 : PLift (many 69 84 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_84 : many 69 84 3 = true := vizMemCalc_run_69_84.down
theorem row_69_84 : Rows 69 84 87 := block run_69_84

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_27_0 : PLift (cut 70 27 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_27_0 : cut 70 27 0 10 = true := vizMemCalc_run_70_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_27_1 : PLift (cut 70 27 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_27_1 : cut 70 27 10 10 = true := vizMemCalc_run_70_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_27_2 : PLift (rest 70 27 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_27_2 : rest 70 27 20 = true := vizMemCalc_run_70_27_2.down
theorem row_70_27 : Rows 70 27 28 := single (bind run_70_27_0 (bind run_70_27_1 run_70_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_65_0 : PLift (cut 70 65 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_65_0 : cut 70 65 0 7 = true := vizMemCalc_run_70_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_65_1 : PLift (rest 70 65 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_65_1 : rest 70 65 7 = true := vizMemCalc_run_70_65_1.down
theorem row_70_65 : Rows 70 65 66 := single (bind run_70_65_0 run_70_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_107_0 : PLift (cut 70 107 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_107_0 : cut 70 107 0 8 = true := vizMemCalc_run_70_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_107_1 : PLift (rest 70 107 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_107_1 : rest 70 107 8 = true := vizMemCalc_run_70_107_1.down
theorem row_70_107 : Rows 70 107 108 := single (bind run_70_107_0 run_70_107_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_63_0 : PLift (rest 71 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_63_0 : rest 71 63 0 = true := vizMemCalc_run_71_63_0.down
theorem row_71_63 : Rows 71 63 64 := single run_71_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_80_0 : PLift (cut 71 80 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_80_0 : cut 71 80 0 15 = true := vizMemCalc_run_71_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_80_1 : PLift (cut 71 80 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_80_1 : cut 71 80 15 4 = true := vizMemCalc_run_71_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_80_2 : PLift (rest 71 80 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_80_2 : rest 71 80 19 = true := vizMemCalc_run_71_80_2.down
theorem row_71_80 : Rows 71 80 81 := single (bind run_71_80_0 (bind run_71_80_1 run_71_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_94 : PLift (many 72 94 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_94 : many 72 94 3 = true := vizMemCalc_run_72_94.down
theorem row_72_94 : Rows 72 94 97 := block run_72_94

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_18_0 : PLift (cut 73 18 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_18_0 : cut 73 18 0 12 = true := vizMemCalc_run_73_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_18_1 : PLift (cut 73 18 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_18_1 : cut 73 18 12 10 = true := vizMemCalc_run_73_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_18_2 : PLift (rest 73 18 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_18_2 : rest 73 18 22 = true := vizMemCalc_run_73_18_2.down
theorem row_73_18 : Rows 73 18 19 := single (bind run_73_18_0 (bind run_73_18_1 run_73_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_54_0 : PLift (cut 73 54 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_54_0 : cut 73 54 0 12 = true := vizMemCalc_run_73_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_54_1 : PLift (cut 73 54 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_54_1 : cut 73 54 12 5 = true := vizMemCalc_run_73_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_54_2 : PLift (cut 73 54 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_54_2 : cut 73 54 17 1 = true := vizMemCalc_run_73_54_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_54_3 : PLift (cut 73 54 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_54_3 : cut 73 54 18 4 = true := vizMemCalc_run_73_54_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_54_4 : PLift (cut 73 54 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_54_4 : cut 73 54 22 4 = true := vizMemCalc_run_73_54_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_54_5 : PLift (rest 73 54 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_54_5 : rest 73 54 26 = true := vizMemCalc_run_73_54_5.down
theorem row_73_54 : Rows 73 54 55 := single (bind run_73_54_0 (bind run_73_54_1 (bind run_73_54_2 (bind run_73_54_3 (bind run_73_54_4 run_73_54_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_108 : PLift (many 73 108 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_108 : many 73 108 2 = true := vizMemCalc_run_73_108.down
theorem row_73_108 : Rows 73 108 110 := block run_73_108

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_36_0 : PLift (cut 74 36 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_36_0 : cut 74 36 0 17 = true := vizMemCalc_run_74_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_36_1 : PLift (cut 74 36 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_36_1 : cut 74 36 17 10 = true := vizMemCalc_run_74_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_36_2 : PLift (cut 74 36 27 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_36_2 : cut 74 36 27 17 = true := vizMemCalc_run_74_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_36_3 : PLift (rest 74 36 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_36_3 : rest 74 36 44 = true := vizMemCalc_run_74_36_3.down
theorem row_74_36 : Rows 74 36 37 := single (bind run_74_36_0 (bind run_74_36_1 (bind run_74_36_2 run_74_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_99_0 : PLift (rest 74 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_99_0 : rest 74 99 0 = true := vizMemCalc_run_74_99_0.down
theorem row_74_99 : Rows 74 99 100 := single run_74_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_107_0 : PLift (rest 74 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_107_0 : rest 74 107 0 = true := vizMemCalc_run_74_107_0.down
theorem row_74_107 : Rows 74 107 108 := single run_74_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_8_0 : PLift (cut 75 8 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_8_0 : cut 75 8 0 21 = true := vizMemCalc_run_75_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_8_1 : PLift (rest 75 8 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_8_1 : rest 75 8 21 = true := vizMemCalc_run_75_8_1.down
theorem row_75_8 : Rows 75 8 9 := single (bind run_75_8_0 run_75_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_104_0 : PLift (cut 75 104 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_104_0 : cut 75 104 0 5 = true := vizMemCalc_run_75_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_104_1 : PLift (cut 75 104 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_104_1 : cut 75 104 5 3 = true := vizMemCalc_run_75_104_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_104_2 : PLift (rest 75 104 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_104_2 : rest 75 104 8 = true := vizMemCalc_run_75_104_2.down
theorem row_75_104 : Rows 75 104 105 := single (bind run_75_104_0 (bind run_75_104_1 run_75_104_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_63_0 : PLift (cut 76 63 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_63_0 : cut 76 63 0 16 = true := vizMemCalc_run_76_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_63_1 : PLift (rest 76 63 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_63_1 : rest 76 63 16 = true := vizMemCalc_run_76_63_1.down
theorem row_76_63 : Rows 76 63 64 := single (bind run_76_63_0 run_76_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_129_0 : PLift (cut 76 129 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_129_0 : cut 76 129 0 9 = true := vizMemCalc_run_76_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_129_1 : PLift (rest 76 129 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_129_1 : rest 76 129 9 = true := vizMemCalc_run_76_129_1.down
theorem row_76_129 : Rows 76 129 130 := single (bind run_76_129_0 run_76_129_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_34_0 : PLift (cut 79 34 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_34_0 : cut 79 34 0 14 = true := vizMemCalc_run_79_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_34_1 : PLift (cut 79 34 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_34_1 : cut 79 34 14 1 = true := vizMemCalc_run_79_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_34_2 : PLift (rest 79 34 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_34_2 : rest 79 34 15 = true := vizMemCalc_run_79_34_2.down
theorem row_79_34 : Rows 79 34 35 := single (bind run_79_34_0 (bind run_79_34_1 run_79_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_43_0 : PLift (cut 80 43 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_43_0 : cut 80 43 0 28 = true := vizMemCalc_run_80_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_43_1 : PLift (rest 80 43 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_43_1 : rest 80 43 28 = true := vizMemCalc_run_80_43_1.down
theorem row_80_43 : Rows 80 43 44 := single (bind run_80_43_0 run_80_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_87 : PLift (many 80 87 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_87 : many 80 87 2 = true := vizMemCalc_run_80_87.down
theorem row_80_87 : Rows 80 87 89 := block run_80_87

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_82_0 : PLift (cut 81 82 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_82_0 : cut 81 82 0 8 = true := vizMemCalc_run_81_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_82_1 : PLift (rest 81 82 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_82_1 : rest 81 82 8 = true := vizMemCalc_run_81_82_1.down
theorem row_81_82 : Rows 81 82 83 := single (bind run_81_82_0 run_81_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_58_0 : PLift (cut 82 58 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_58_0 : cut 82 58 0 20 = true := vizMemCalc_run_82_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_58_1 : PLift (cut 82 58 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_58_1 : cut 82 58 20 12 = true := vizMemCalc_run_82_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_58_2 : PLift (rest 82 58 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_58_2 : rest 82 58 32 = true := vizMemCalc_run_82_58_2.down
theorem row_82_58 : Rows 82 58 59 := single (bind run_82_58_0 (bind run_82_58_1 run_82_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_11 : PLift (many 84 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_11 : many 84 11 2 = true := vizMemCalc_run_84_11.down
theorem row_84_11 : Rows 84 11 13 := block run_84_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_21_0 : PLift (cut 87 21 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_21_0 : cut 87 21 0 18 = true := vizMemCalc_run_87_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_21_1 : PLift (rest 87 21 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_21_1 : rest 87 21 18 = true := vizMemCalc_run_87_21_1.down
theorem row_87_21 : Rows 87 21 22 := single (bind run_87_21_0 run_87_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_118_0 : PLift (rest 88 118 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_118_0 : rest 88 118 0 = true := vizMemCalc_run_88_118_0.down
theorem row_88_118 : Rows 88 118 119 := single run_88_118_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_8_0 : PLift (cut 89 8 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_8_0 : cut 89 8 0 9 = true := vizMemCalc_run_89_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_8_1 : PLift (cut 89 8 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_8_1 : cut 89 8 9 2 = true := vizMemCalc_run_89_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_8_2 : PLift (cut 89 8 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_8_2 : cut 89 8 11 5 = true := vizMemCalc_run_89_8_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_8_3 : PLift (rest 89 8 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_8_3 : rest 89 8 16 = true := vizMemCalc_run_89_8_3.down
theorem row_89_8 : Rows 89 8 9 := single (bind run_89_8_0 (bind run_89_8_1 (bind run_89_8_2 run_89_8_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_62_0 : PLift (cut 89 62 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_62_0 : cut 89 62 0 12 = true := vizMemCalc_run_89_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_62_1 : PLift (cut 89 62 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_62_1 : cut 89 62 12 6 = true := vizMemCalc_run_89_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_62_2 : PLift (cut 89 62 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_62_2 : cut 89 62 18 11 = true := vizMemCalc_run_89_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_62_3 : PLift (cut 89 62 29 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_62_3 : cut 89 62 29 3 = true := vizMemCalc_run_89_62_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_62_4 : PLift (rest 89 62 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_62_4 : rest 89 62 32 = true := vizMemCalc_run_89_62_4.down
theorem row_89_62 : Rows 89 62 63 := single (bind run_89_62_0 (bind run_89_62_1 (bind run_89_62_2 (bind run_89_62_3 run_89_62_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_64_0 : PLift (cut 89 64 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_64_0 : cut 89 64 0 19 = true := vizMemCalc_run_89_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_64_1 : PLift (cut 89 64 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_64_1 : cut 89 64 19 4 = true := vizMemCalc_run_89_64_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_64_2 : PLift (cut 89 64 23 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_64_2 : cut 89 64 23 14 = true := vizMemCalc_run_89_64_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_64_3 : PLift (rest 89 64 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_64_3 : rest 89 64 37 = true := vizMemCalc_run_89_64_3.down
theorem row_89_64 : Rows 89 64 65 := single (bind run_89_64_0 (bind run_89_64_1 (bind run_89_64_2 run_89_64_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_83_0 : PLift (rest 89 83 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_83_0 : rest 89 83 0 = true := vizMemCalc_run_89_83_0.down
theorem row_89_83 : Rows 89 83 84 := single run_89_83_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_114_0 : PLift (cut 90 114 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_114_0 : cut 90 114 0 8 = true := vizMemCalc_run_90_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_114_1 : PLift (rest 90 114 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_114_1 : rest 90 114 8 = true := vizMemCalc_run_90_114_1.down
theorem row_90_114 : Rows 90 114 115 := single (bind run_90_114_0 run_90_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_11_0 : PLift (cut 97 11 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_11_0 : cut 97 11 0 2 = true := vizMemCalc_run_97_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_11_1 : PLift (cut 97 11 2 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_11_1 : cut 97 11 2 3 = true := vizMemCalc_run_97_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_11_2 : PLift (rest 97 11 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_11_2 : rest 97 11 5 = true := vizMemCalc_run_97_11_2.down
theorem row_97_11 : Rows 97 11 12 := single (bind run_97_11_0 (bind run_97_11_1 run_97_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_104_0 : PLift (cut 97 104 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_104_0 : cut 97 104 0 9 = true := vizMemCalc_run_97_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_104_1 : PLift (rest 97 104 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_104_1 : rest 97 104 9 = true := vizMemCalc_run_97_104_1.down
theorem row_97_104 : Rows 97 104 105 := single (bind run_97_104_0 run_97_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_112_0 : PLift (rest 98 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_112_0 : rest 98 112 0 = true := vizMemCalc_run_98_112_0.down
theorem row_98_112 : Rows 98 112 113 := single run_98_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_116_0 : PLift (rest 98 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_116_0 : rest 98 116 0 = true := vizMemCalc_run_98_116_0.down
theorem row_98_116 : Rows 98 116 117 := single run_98_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_40_0 : PLift (cut 105 40 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_40_0 : cut 105 40 0 23 = true := vizMemCalc_run_105_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_40_1 : PLift (cut 105 40 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_40_1 : cut 105 40 23 8 = true := vizMemCalc_run_105_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_40_2 : PLift (rest 105 40 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_40_2 : rest 105 40 31 = true := vizMemCalc_run_105_40_2.down
theorem row_105_40 : Rows 105 40 41 := single (bind run_105_40_0 (bind run_105_40_1 run_105_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_51_0 : PLift (cut 105 51 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_51_0 : cut 105 51 0 22 = true := vizMemCalc_run_105_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_51_1 : PLift (cut 105 51 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_51_1 : cut 105 51 22 6 = true := vizMemCalc_run_105_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_51_2 : PLift (cut 105 51 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_51_2 : cut 105 51 28 4 = true := vizMemCalc_run_105_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_51_3 : PLift (cut 105 51 32 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_51_3 : cut 105 51 32 9 = true := vizMemCalc_run_105_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_51_4 : PLift (rest 105 51 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_51_4 : rest 105 51 41 = true := vizMemCalc_run_105_51_4.down
theorem row_105_51 : Rows 105 51 52 := single (bind run_105_51_0 (bind run_105_51_1 (bind run_105_51_2 (bind run_105_51_3 run_105_51_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_0 : PLift (cut 105 63 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_0 : cut 105 63 0 16 = true := vizMemCalc_run_105_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_1 : PLift (cut 105 63 16 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_1 : cut 105 63 16 2 = true := vizMemCalc_run_105_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_2 : PLift (cut 105 63 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_2 : cut 105 63 18 3 = true := vizMemCalc_run_105_63_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_3 : PLift (cut 105 63 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_3 : cut 105 63 21 1 = true := vizMemCalc_run_105_63_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_4 : PLift (cut 105 63 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_4 : cut 105 63 22 1 = true := vizMemCalc_run_105_63_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_5 : PLift (cut 105 63 23 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_5 : cut 105 63 23 2 = true := vizMemCalc_run_105_63_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_6 : PLift (cut 105 63 25 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_6 : cut 105 63 25 7 = true := vizMemCalc_run_105_63_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_7 : PLift (cut 105 63 32 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_7 : cut 105 63 32 2 = true := vizMemCalc_run_105_63_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_8 : PLift (cut 105 63 34 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_63_8 : cut 105 63 34 4 = true := vizMemCalc_run_105_63_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_63_9 : PLift (rest 105 63 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_63_9 : rest 105 63 38 = true := vizMemCalc_run_105_63_9.down
theorem row_105_63 : Rows 105 63 64 := single (bind run_105_63_0 (bind run_105_63_1 (bind run_105_63_2 (bind run_105_63_3 (bind run_105_63_4 (bind run_105_63_5 (bind run_105_63_6 (bind run_105_63_7 (bind run_105_63_8 run_105_63_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_33 : PLift (many 107 33 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_33 : many 107 33 5 = true := vizMemCalc_run_107_33.down
theorem row_107_33 : Rows 107 33 38 := block run_107_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_20 : PLift (many 109 20 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_20 : many 109 20 2 = true := vizMemCalc_run_109_20.down
theorem row_109_20 : Rows 109 20 22 := block run_109_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_27 : PLift (many 113 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_27 : many 113 27 2 = true := vizMemCalc_run_113_27.down
theorem row_113_27 : Rows 113 27 29 := block run_113_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_18_0 : PLift (cut 118 18 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_18_0 : cut 118 18 0 6 = true := vizMemCalc_run_118_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_18_1 : PLift (cut 118 18 6 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_18_1 : cut 118 18 6 15 = true := vizMemCalc_run_118_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_18_2 : PLift (rest 118 18 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_18_2 : rest 118 18 21 = true := vizMemCalc_run_118_18_2.down
theorem row_118_18 : Rows 118 18 19 := single (bind run_118_18_0 (bind run_118_18_1 run_118_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_23_0 : PLift (cut 118 23 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_23_0 : cut 118 23 0 23 = true := vizMemCalc_run_118_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_23_1 : PLift (rest 118 23 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_23_1 : rest 118 23 23 = true := vizMemCalc_run_118_23_1.down
theorem row_118_23 : Rows 118 23 24 := single (bind run_118_23_0 run_118_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_36_0 : PLift (cut 118 36 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_36_0 : cut 118 36 0 12 = true := vizMemCalc_run_118_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_36_1 : PLift (cut 118 36 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_36_1 : cut 118 36 12 10 = true := vizMemCalc_run_118_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_36_2 : PLift (rest 118 36 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_36_2 : rest 118 36 22 = true := vizMemCalc_run_118_36_2.down
theorem row_118_36 : Rows 118 36 37 := single (bind run_118_36_0 (bind run_118_36_1 run_118_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_77_0 : PLift (cut 119 77 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_77_0 : cut 119 77 0 10 = true := vizMemCalc_run_119_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_77_1 : PLift (rest 119 77 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_77_1 : rest 119 77 10 = true := vizMemCalc_run_119_77_1.down
theorem row_119_77 : Rows 119 77 78 := single (bind run_119_77_0 run_119_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_44_0 : PLift (cut 122 44 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_44_0 : cut 122 44 0 18 = true := vizMemCalc_run_122_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_44_1 : PLift (rest 122 44 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_44_1 : rest 122 44 18 = true := vizMemCalc_run_122_44_1.down
theorem row_122_44 : Rows 122 44 45 := single (bind run_122_44_0 run_122_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_103_0 : PLift (rest 125 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_103_0 : rest 125 103 0 = true := vizMemCalc_run_125_103_0.down
theorem row_125_103 : Rows 125 103 104 := single run_125_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_10_0 : PLift (cut 126 10 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_10_0 : cut 126 10 0 5 = true := vizMemCalc_run_126_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_10_1 : PLift (rest 126 10 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_10_1 : rest 126 10 5 = true := vizMemCalc_run_126_10_1.down
theorem row_126_10 : Rows 126 10 11 := single (bind run_126_10_0 run_126_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_29_0 : PLift (cut 126 29 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_29_0 : cut 126 29 0 8 = true := vizMemCalc_run_126_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_29_1 : PLift (rest 126 29 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_29_1 : rest 126 29 8 = true := vizMemCalc_run_126_29_1.down
theorem row_126_29 : Rows 126 29 30 := single (bind run_126_29_0 run_126_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_33_0 : PLift (cut 127 33 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_33_0 : cut 127 33 0 16 = true := vizMemCalc_run_127_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_33_1 : PLift (rest 127 33 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_33_1 : rest 127 33 16 = true := vizMemCalc_run_127_33_1.down
theorem row_127_33 : Rows 127 33 34 := single (bind run_127_33_0 run_127_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_61 : PLift (many 127 61 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_61 : many 127 61 2 = true := vizMemCalc_run_127_61.down
theorem row_127_61 : Rows 127 61 63 := block run_127_61

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_59_0 : PLift (rest 128 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_59_0 : rest 128 59 0 = true := vizMemCalc_run_128_59_0.down
theorem row_128_59 : Rows 128 59 60 := single run_128_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_118_0 : PLift (cut 129 118 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_118_0 : cut 129 118 0 13 = true := vizMemCalc_run_129_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_118_1 : PLift (rest 129 118 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_118_1 : rest 129 118 13 = true := vizMemCalc_run_129_118_1.down
theorem row_129_118 : Rows 129 118 119 := single (bind run_129_118_0 run_129_118_1)


end KTen.SupportBatch
