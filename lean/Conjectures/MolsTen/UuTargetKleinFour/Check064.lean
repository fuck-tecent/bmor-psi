import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_11 : PLift (many 17 11 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_17_11 : many 17 11 3 = true := vizMemCalc_run_17_11.down
theorem row_17_11 : Rows 17 11 14 := block run_17_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_24_0 : PLift (rest 21 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_24_0 : rest 21 24 0 = true := vizMemCalc_run_21_24_0.down
theorem row_21_24 : Rows 21 24 25 := single run_21_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_23_0 : PLift (rest 28 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_23_0 : rest 28 23 0 = true := vizMemCalc_run_28_23_0.down
theorem row_28_23 : Rows 28 23 24 := single run_28_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_41_23 : PLift (many 41 23 12 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_41_23 : many 41 23 12 = true := vizMemCalc_run_41_23.down
theorem row_41_23 : Rows 41 23 35 := block run_41_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_49_0 : PLift (cut 47 49 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_49_0 : cut 47 49 0 20 = true := vizMemCalc_run_47_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_49_1 : PLift (cut 47 49 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_49_1 : cut 47 49 20 13 = true := vizMemCalc_run_47_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_49_2 : PLift (rest 47 49 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_49_2 : rest 47 49 33 = true := vizMemCalc_run_47_49_2.down
theorem row_47_49 : Rows 47 49 50 := single (bind run_47_49_0 (bind run_47_49_1 run_47_49_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_110_0 : PLift (rest 48 110 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_110_0 : rest 48 110 0 = true := vizMemCalc_run_48_110_0.down
theorem row_48_110 : Rows 48 110 111 := single run_48_110_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_111 : PLift (many 48 111 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_111 : many 48 111 2 = true := vizMemCalc_run_48_111.down
theorem row_48_111 : Rows 48 111 113 := block run_48_111

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_69_0 : PLift (cut 49 69 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_69_0 : cut 49 69 0 13 = true := vizMemCalc_run_49_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_69_1 : PLift (rest 49 69 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_69_1 : rest 49 69 13 = true := vizMemCalc_run_49_69_1.down
theorem row_49_69 : Rows 49 69 70 := single (bind run_49_69_0 run_49_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_70 : PLift (many 49 70 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_49_70 : many 49 70 3 = true := vizMemCalc_run_49_70.down
theorem row_49_70 : Rows 49 70 73 := block run_49_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_106_0 : PLift (rest 49 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_106_0 : rest 49 106 0 = true := vizMemCalc_run_49_106_0.down
theorem row_49_106 : Rows 49 106 107 := single run_49_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_35_0 : PLift (rest 50 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_35_0 : rest 50 35 0 = true := vizMemCalc_run_50_35_0.down
theorem row_50_35 : Rows 50 35 36 := single run_50_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_126_0 : PLift (cut 50 126 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_126_0 : cut 50 126 0 4 = true := vizMemCalc_run_50_126_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_126_1 : PLift (cut 50 126 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_126_1 : cut 50 126 4 5 = true := vizMemCalc_run_50_126_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_126_2 : PLift (rest 50 126 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_126_2 : rest 50 126 9 = true := vizMemCalc_run_50_126_2.down
theorem row_50_126 : Rows 50 126 127 := single (bind run_50_126_0 (bind run_50_126_1 run_50_126_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_0_0 : PLift (cut 51 0 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_0_0 : cut 51 0 0 12 = true := vizMemCalc_run_51_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_0_1 : PLift (cut 51 0 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_0_1 : cut 51 0 12 4 = true := vizMemCalc_run_51_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_0_2 : PLift (cut 51 0 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_0_2 : cut 51 0 16 1 = true := vizMemCalc_run_51_0_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_0_3 : PLift (rest 51 0 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_0_3 : rest 51 0 17 = true := vizMemCalc_run_51_0_3.down
theorem row_51_0 : Rows 51 0 1 := single (bind run_51_0_0 (bind run_51_0_1 (bind run_51_0_2 run_51_0_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_74_0 : PLift (cut 51 74 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_74_0 : cut 51 74 0 10 = true := vizMemCalc_run_51_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_74_1 : PLift (cut 51 74 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_74_1 : cut 51 74 10 6 = true := vizMemCalc_run_51_74_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_74_2 : PLift (rest 51 74 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_74_2 : rest 51 74 16 = true := vizMemCalc_run_51_74_2.down
theorem row_51_74 : Rows 51 74 75 := single (bind run_51_74_0 (bind run_51_74_1 run_51_74_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_16_0 : PLift (cut 52 16 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_16_0 : cut 52 16 0 24 = true := vizMemCalc_run_52_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_16_1 : PLift (rest 52 16 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_16_1 : rest 52 16 24 = true := vizMemCalc_run_52_16_1.down
theorem row_52_16 : Rows 52 16 17 := single (bind run_52_16_0 run_52_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_107_0 : PLift (cut 52 107 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_107_0 : cut 52 107 0 6 = true := vizMemCalc_run_52_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_107_1 : PLift (rest 52 107 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_107_1 : rest 52 107 6 = true := vizMemCalc_run_52_107_1.down
theorem row_52_107 : Rows 52 107 108 := single (bind run_52_107_0 run_52_107_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_118_0 : PLift (cut 52 118 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_118_0 : cut 52 118 0 6 = true := vizMemCalc_run_52_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_118_1 : PLift (cut 52 118 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_118_1 : cut 52 118 6 3 = true := vizMemCalc_run_52_118_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_118_2 : PLift (rest 52 118 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_118_2 : rest 52 118 9 = true := vizMemCalc_run_52_118_2.down
theorem row_52_118 : Rows 52 118 119 := single (bind run_52_118_0 (bind run_52_118_1 run_52_118_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_9_0 : PLift (rest 54 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_9_0 : rest 54 9 0 = true := vizMemCalc_run_54_9_0.down
theorem row_54_9 : Rows 54 9 10 := single run_54_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_26_0 : PLift (cut 58 26 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_26_0 : cut 58 26 0 12 = true := vizMemCalc_run_58_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_26_1 : PLift (cut 58 26 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_26_1 : cut 58 26 12 6 = true := vizMemCalc_run_58_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_26_2 : PLift (cut 58 26 18 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_26_2 : cut 58 26 18 7 = true := vizMemCalc_run_58_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_26_3 : PLift (cut 58 26 25 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_26_3 : cut 58 26 25 7 = true := vizMemCalc_run_58_26_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_26_4 : PLift (cut 58 26 32 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_26_4 : cut 58 26 32 8 = true := vizMemCalc_run_58_26_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_26_5 : PLift (rest 58 26 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_26_5 : rest 58 26 40 = true := vizMemCalc_run_58_26_5.down
theorem row_58_26 : Rows 58 26 27 := single (bind run_58_26_0 (bind run_58_26_1 (bind run_58_26_2 (bind run_58_26_3 (bind run_58_26_4 run_58_26_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_104_0 : PLift (cut 58 104 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_104_0 : cut 58 104 0 10 = true := vizMemCalc_run_58_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_104_1 : PLift (rest 58 104 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_104_1 : rest 58 104 10 = true := vizMemCalc_run_58_104_1.down
theorem row_58_104 : Rows 58 104 105 := single (bind run_58_104_0 run_58_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_33_0 : PLift (cut 59 33 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_33_0 : cut 59 33 0 33 = true := vizMemCalc_run_59_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_33_1 : PLift (rest 59 33 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_33_1 : rest 59 33 33 = true := vizMemCalc_run_59_33_1.down
theorem row_59_33 : Rows 59 33 34 := single (bind run_59_33_0 run_59_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_43_0 : PLift (cut 59 43 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_43_0 : cut 59 43 0 13 = true := vizMemCalc_run_59_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_43_1 : PLift (cut 59 43 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_43_1 : cut 59 43 13 10 = true := vizMemCalc_run_59_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_43_2 : PLift (cut 59 43 23 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_43_2 : cut 59 43 23 12 = true := vizMemCalc_run_59_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_43_3 : PLift (rest 59 43 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_43_3 : rest 59 43 35 = true := vizMemCalc_run_59_43_3.down
theorem row_59_43 : Rows 59 43 44 := single (bind run_59_43_0 (bind run_59_43_1 (bind run_59_43_2 run_59_43_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_23_0 : PLift (rest 63 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_23_0 : rest 63 23 0 = true := vizMemCalc_run_63_23_0.down
theorem row_63_23 : Rows 63 23 24 := single run_63_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_18_0 : PLift (cut 67 18 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_18_0 : cut 67 18 0 5 = true := vizMemCalc_run_67_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_18_1 : PLift (rest 67 18 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_18_1 : rest 67 18 5 = true := vizMemCalc_run_67_18_1.down
theorem row_67_18 : Rows 67 18 19 := single (bind run_67_18_0 run_67_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_46_0 : PLift (rest 67 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_46_0 : rest 67 46 0 = true := vizMemCalc_run_67_46_0.down
theorem row_67_46 : Rows 67 46 47 := single run_67_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_66 : PLift (many 67 66 12 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_66 : many 67 66 12 = true := vizMemCalc_run_67_66.down
theorem row_67_66 : Rows 67 66 78 := block run_67_66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_22_0 : PLift (cut 69 22 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_22_0 : cut 69 22 0 24 = true := vizMemCalc_run_69_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_22_1 : PLift (rest 69 22 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_22_1 : rest 69 22 24 = true := vizMemCalc_run_69_22_1.down
theorem row_69_22 : Rows 69 22 23 := single (bind run_69_22_0 run_69_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_22_0 : PLift (rest 70 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_22_0 : rest 70 22 0 = true := vizMemCalc_run_70_22_0.down
theorem row_70_22 : Rows 70 22 23 := single run_70_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_15_0 : PLift (rest 72 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_15_0 : rest 72 15 0 = true := vizMemCalc_run_72_15_0.down
theorem row_72_15 : Rows 72 15 16 := single run_72_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_76_0 : PLift (rest 72 76 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_76_0 : rest 72 76 0 = true := vizMemCalc_run_72_76_0.down
theorem row_72_76 : Rows 72 76 77 := single run_72_76_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_100_0 : PLift (rest 73 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_100_0 : rest 73 100 0 = true := vizMemCalc_run_73_100_0.down
theorem row_73_100 : Rows 73 100 101 := single run_73_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_4_0 : PLift (rest 74 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_4_0 : rest 74 4 0 = true := vizMemCalc_run_74_4_0.down
theorem row_74_4 : Rows 74 4 5 := single run_74_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_79_0 : PLift (cut 74 79 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_79_0 : cut 74 79 0 14 = true := vizMemCalc_run_74_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_79_1 : PLift (cut 74 79 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_79_1 : cut 74 79 14 11 = true := vizMemCalc_run_74_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_79_2 : PLift (rest 74 79 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_79_2 : rest 74 79 25 = true := vizMemCalc_run_74_79_2.down
theorem row_74_79 : Rows 74 79 80 := single (bind run_74_79_0 (bind run_74_79_1 run_74_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_102_0 : PLift (cut 74 102 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_102_0 : cut 74 102 0 4 = true := vizMemCalc_run_74_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_102_1 : PLift (cut 74 102 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_102_1 : cut 74 102 4 1 = true := vizMemCalc_run_74_102_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_102_2 : PLift (rest 74 102 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_102_2 : rest 74 102 5 = true := vizMemCalc_run_74_102_2.down
theorem row_74_102 : Rows 74 102 103 := single (bind run_74_102_0 (bind run_74_102_1 run_74_102_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_2_0 : PLift (rest 75 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_2_0 : rest 75 2 0 = true := vizMemCalc_run_75_2_0.down
theorem row_75_2 : Rows 75 2 3 := single run_75_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_39_0 : PLift (rest 75 39 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_39_0 : rest 75 39 0 = true := vizMemCalc_run_75_39_0.down
theorem row_75_39 : Rows 75 39 40 := single run_75_39_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_26_0 : PLift (cut 76 26 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_26_0 : cut 76 26 0 10 = true := vizMemCalc_run_76_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_26_1 : PLift (cut 76 26 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_26_1 : cut 76 26 10 4 = true := vizMemCalc_run_76_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_26_2 : PLift (cut 76 26 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_26_2 : cut 76 26 14 10 = true := vizMemCalc_run_76_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_26_3 : PLift (cut 76 26 24 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_26_3 : cut 76 26 24 7 = true := vizMemCalc_run_76_26_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_26_4 : PLift (cut 76 26 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_26_4 : cut 76 26 31 1 = true := vizMemCalc_run_76_26_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_26_5 : PLift (cut 76 26 32 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_26_5 : cut 76 26 32 4 = true := vizMemCalc_run_76_26_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_26_6 : PLift (rest 76 26 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_26_6 : rest 76 26 36 = true := vizMemCalc_run_76_26_6.down
theorem row_76_26 : Rows 76 26 27 := single (bind run_76_26_0 (bind run_76_26_1 (bind run_76_26_2 (bind run_76_26_3 (bind run_76_26_4 (bind run_76_26_5 run_76_26_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_54_0 : PLift (cut 76 54 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_54_0 : cut 76 54 0 21 = true := vizMemCalc_run_76_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_54_1 : PLift (cut 76 54 21 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_54_1 : cut 76 54 21 15 = true := vizMemCalc_run_76_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_54_2 : PLift (rest 76 54 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_54_2 : rest 76 54 36 = true := vizMemCalc_run_76_54_2.down
theorem row_76_54 : Rows 76 54 55 := single (bind run_76_54_0 (bind run_76_54_1 run_76_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_118_0 : PLift (cut 76 118 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_118_0 : cut 76 118 0 11 = true := vizMemCalc_run_76_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_118_1 : PLift (rest 76 118 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_118_1 : rest 76 118 11 = true := vizMemCalc_run_76_118_1.down
theorem row_76_118 : Rows 76 118 119 := single (bind run_76_118_0 run_76_118_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_132_0 : PLift (cut 76 132 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_132_0 : cut 76 132 0 5 = true := vizMemCalc_run_76_132_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_132_1 : PLift (cut 76 132 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_132_1 : cut 76 132 5 4 = true := vizMemCalc_run_76_132_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_132_2 : PLift (rest 76 132 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_132_2 : rest 76 132 9 = true := vizMemCalc_run_76_132_2.down
theorem row_76_132 : Rows 76 132 133 := single (bind run_76_132_0 (bind run_76_132_1 run_76_132_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_15_0 : PLift (cut 78 15 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_15_0 : cut 78 15 0 11 = true := vizMemCalc_run_78_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_15_1 : PLift (rest 78 15 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_15_1 : rest 78 15 11 = true := vizMemCalc_run_78_15_1.down
theorem row_78_15 : Rows 78 15 16 := single (bind run_78_15_0 run_78_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_20_0 : PLift (cut 78 20 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_20_0 : cut 78 20 0 6 = true := vizMemCalc_run_78_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_20_1 : PLift (rest 78 20 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_20_1 : rest 78 20 6 = true := vizMemCalc_run_78_20_1.down
theorem row_78_20 : Rows 78 20 21 := single (bind run_78_20_0 run_78_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_20_0 : PLift (rest 80 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_20_0 : rest 80 20 0 = true := vizMemCalc_run_80_20_0.down
theorem row_80_20 : Rows 80 20 21 := single run_80_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_73 : PLift (many 80 73 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_73 : many 80 73 3 = true := vizMemCalc_run_80_73.down
theorem row_80_73 : Rows 80 73 76 := block run_80_73

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_3_0 : PLift (rest 82 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_3_0 : rest 82 3 0 = true := vizMemCalc_run_82_3_0.down
theorem row_82_3 : Rows 82 3 4 := single run_82_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_60_0 : PLift (cut 82 60 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_60_0 : cut 82 60 0 27 = true := vizMemCalc_run_82_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_60_1 : PLift (cut 82 60 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_60_1 : cut 82 60 27 4 = true := vizMemCalc_run_82_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_60_2 : PLift (cut 82 60 31 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_60_2 : cut 82 60 31 6 = true := vizMemCalc_run_82_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_60_3 : PLift (rest 82 60 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_60_3 : rest 82 60 37 = true := vizMemCalc_run_82_60_3.down
theorem row_82_60 : Rows 82 60 61 := single (bind run_82_60_0 (bind run_82_60_1 (bind run_82_60_2 run_82_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_111_0 : PLift (cut 82 111 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_111_0 : cut 82 111 0 8 = true := vizMemCalc_run_82_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_111_1 : PLift (rest 82 111 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_111_1 : rest 82 111 8 = true := vizMemCalc_run_82_111_1.down
theorem row_82_111 : Rows 82 111 112 := single (bind run_82_111_0 run_82_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_18_0 : PLift (cut 85 18 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_18_0 : cut 85 18 0 8 = true := vizMemCalc_run_85_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_18_1 : PLift (rest 85 18 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_18_1 : rest 85 18 8 = true := vizMemCalc_run_85_18_1.down
theorem row_85_18 : Rows 85 18 19 := single (bind run_85_18_0 run_85_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_44_0 : PLift (cut 87 44 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_44_0 : cut 87 44 0 26 = true := vizMemCalc_run_87_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_44_1 : PLift (rest 87 44 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_44_1 : rest 87 44 26 = true := vizMemCalc_run_87_44_1.down
theorem row_87_44 : Rows 87 44 45 := single (bind run_87_44_0 run_87_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_41_0 : PLift (cut 89 41 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_41_0 : cut 89 41 0 19 = true := vizMemCalc_run_89_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_41_1 : PLift (cut 89 41 19 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_41_1 : cut 89 41 19 13 = true := vizMemCalc_run_89_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_41_2 : PLift (rest 89 41 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_41_2 : rest 89 41 32 = true := vizMemCalc_run_89_41_2.down
theorem row_89_41 : Rows 89 41 42 := single (bind run_89_41_0 (bind run_89_41_1 run_89_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_105_0 : PLift (rest 90 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_105_0 : rest 90 105 0 = true := vizMemCalc_run_90_105_0.down
theorem row_90_105 : Rows 90 105 106 := single run_90_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_111_0 : PLift (cut 90 111 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_111_0 : cut 90 111 0 10 = true := vizMemCalc_run_90_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_111_1 : PLift (rest 90 111 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_111_1 : rest 90 111 10 = true := vizMemCalc_run_90_111_1.down
theorem row_90_111 : Rows 90 111 112 := single (bind run_90_111_0 run_90_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_129_0 : PLift (cut 90 129 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_129_0 : cut 90 129 0 8 = true := vizMemCalc_run_90_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_129_1 : PLift (cut 90 129 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_129_1 : cut 90 129 8 3 = true := vizMemCalc_run_90_129_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_129_2 : PLift (rest 90 129 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_129_2 : rest 90 129 11 = true := vizMemCalc_run_90_129_2.down
theorem row_90_129 : Rows 90 129 130 := single (bind run_90_129_0 (bind run_90_129_1 run_90_129_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_39_0 : PLift (cut 98 39 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_39_0 : cut 98 39 0 11 = true := vizMemCalc_run_98_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_39_1 : PLift (cut 98 39 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_39_1 : cut 98 39 11 4 = true := vizMemCalc_run_98_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_39_2 : PLift (cut 98 39 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_39_2 : cut 98 39 15 7 = true := vizMemCalc_run_98_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_39_3 : PLift (cut 98 39 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_39_3 : cut 98 39 22 5 = true := vizMemCalc_run_98_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_39_4 : PLift (rest 98 39 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_39_4 : rest 98 39 27 = true := vizMemCalc_run_98_39_4.down
theorem row_98_39 : Rows 98 39 40 := single (bind run_98_39_0 (bind run_98_39_1 (bind run_98_39_2 (bind run_98_39_3 run_98_39_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_60_0 : PLift (cut 98 60 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_60_0 : cut 98 60 0 20 = true := vizMemCalc_run_98_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_60_1 : PLift (cut 98 60 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_60_1 : cut 98 60 20 7 = true := vizMemCalc_run_98_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_60_2 : PLift (cut 98 60 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_60_2 : cut 98 60 27 8 = true := vizMemCalc_run_98_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_60_3 : PLift (rest 98 60 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_60_3 : rest 98 60 35 = true := vizMemCalc_run_98_60_3.down
theorem row_98_60 : Rows 98 60 61 := single (bind run_98_60_0 (bind run_98_60_1 (bind run_98_60_2 run_98_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_71_0 : PLift (rest 98 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_71_0 : rest 98 71 0 = true := vizMemCalc_run_98_71_0.down
theorem row_98_71 : Rows 98 71 72 := single run_98_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_76_0 : PLift (cut 98 76 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_76_0 : cut 98 76 0 6 = true := vizMemCalc_run_98_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_76_1 : PLift (cut 98 76 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_76_1 : cut 98 76 6 4 = true := vizMemCalc_run_98_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_76_2 : PLift (cut 98 76 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_76_2 : cut 98 76 10 6 = true := vizMemCalc_run_98_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_76_3 : PLift (rest 98 76 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_76_3 : rest 98 76 16 = true := vizMemCalc_run_98_76_3.down
theorem row_98_76 : Rows 98 76 77 := single (bind run_98_76_0 (bind run_98_76_1 (bind run_98_76_2 run_98_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_80_0 : PLift (cut 98 80 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_80_0 : cut 98 80 0 7 = true := vizMemCalc_run_98_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_80_1 : PLift (cut 98 80 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_80_1 : cut 98 80 7 10 = true := vizMemCalc_run_98_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_80_2 : PLift (rest 98 80 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_80_2 : rest 98 80 17 = true := vizMemCalc_run_98_80_2.down
theorem row_98_80 : Rows 98 80 81 := single (bind run_98_80_0 (bind run_98_80_1 run_98_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_114_0 : PLift (cut 98 114 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_114_0 : cut 98 114 0 10 = true := vizMemCalc_run_98_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_114_1 : PLift (rest 98 114 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_114_1 : rest 98 114 10 = true := vizMemCalc_run_98_114_1.down
theorem row_98_114 : Rows 98 114 115 := single (bind run_98_114_0 run_98_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_38_0 : PLift (cut 101 38 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_38_0 : cut 101 38 0 6 = true := vizMemCalc_run_101_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_38_1 : PLift (cut 101 38 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_38_1 : cut 101 38 6 5 = true := vizMemCalc_run_101_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_38_2 : PLift (cut 101 38 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_38_2 : cut 101 38 11 4 = true := vizMemCalc_run_101_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_38_3 : PLift (cut 101 38 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_38_3 : cut 101 38 15 5 = true := vizMemCalc_run_101_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_38_4 : PLift (cut 101 38 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_38_4 : cut 101 38 20 6 = true := vizMemCalc_run_101_38_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_38_5 : PLift (cut 101 38 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_38_5 : cut 101 38 26 4 = true := vizMemCalc_run_101_38_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_38_6 : PLift (rest 101 38 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_38_6 : rest 101 38 30 = true := vizMemCalc_run_101_38_6.down
theorem row_101_38 : Rows 101 38 39 := single (bind run_101_38_0 (bind run_101_38_1 (bind run_101_38_2 (bind run_101_38_3 (bind run_101_38_4 (bind run_101_38_5 run_101_38_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_81_0 : PLift (cut 101 81 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_81_0 : cut 101 81 0 19 = true := vizMemCalc_run_101_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_81_1 : PLift (rest 101 81 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_81_1 : rest 101 81 19 = true := vizMemCalc_run_101_81_1.down
theorem row_101_81 : Rows 101 81 82 := single (bind run_101_81_0 run_101_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_16_0 : PLift (cut 102 16 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_16_0 : cut 102 16 0 8 = true := vizMemCalc_run_102_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_16_1 : PLift (cut 102 16 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_16_1 : cut 102 16 8 6 = true := vizMemCalc_run_102_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_16_2 : PLift (rest 102 16 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_16_2 : rest 102 16 14 = true := vizMemCalc_run_102_16_2.down
theorem row_102_16 : Rows 102 16 17 := single (bind run_102_16_0 (bind run_102_16_1 run_102_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_20_0 : PLift (cut 102 20 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_20_0 : cut 102 20 0 17 = true := vizMemCalc_run_102_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_20_1 : PLift (rest 102 20 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_20_1 : rest 102 20 17 = true := vizMemCalc_run_102_20_1.down
theorem row_102_20 : Rows 102 20 21 := single (bind run_102_20_0 run_102_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_58_0 : PLift (cut 102 58 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_58_0 : cut 102 58 0 13 = true := vizMemCalc_run_102_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_58_1 : PLift (cut 102 58 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_58_1 : cut 102 58 13 7 = true := vizMemCalc_run_102_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_58_2 : PLift (cut 102 58 20 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_58_2 : cut 102 58 20 11 = true := vizMemCalc_run_102_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_58_3 : PLift (cut 102 58 31 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_58_3 : cut 102 58 31 6 = true := vizMemCalc_run_102_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_58_4 : PLift (rest 102 58 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_58_4 : rest 102 58 37 = true := vizMemCalc_run_102_58_4.down
theorem row_102_58 : Rows 102 58 59 := single (bind run_102_58_0 (bind run_102_58_1 (bind run_102_58_2 (bind run_102_58_3 run_102_58_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_75_0 : PLift (cut 102 75 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_75_0 : cut 102 75 0 11 = true := vizMemCalc_run_102_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_75_1 : PLift (rest 102 75 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_75_1 : rest 102 75 11 = true := vizMemCalc_run_102_75_1.down
theorem row_102_75 : Rows 102 75 76 := single (bind run_102_75_0 run_102_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_24_0 : PLift (cut 103 24 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_24_0 : cut 103 24 0 12 = true := vizMemCalc_run_103_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_24_1 : PLift (cut 103 24 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_24_1 : cut 103 24 12 10 = true := vizMemCalc_run_103_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_24_2 : PLift (cut 103 24 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_24_2 : cut 103 24 22 4 = true := vizMemCalc_run_103_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_24_3 : PLift (rest 103 24 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_24_3 : rest 103 24 26 = true := vizMemCalc_run_103_24_3.down
theorem row_103_24 : Rows 103 24 25 := single (bind run_103_24_0 (bind run_103_24_1 (bind run_103_24_2 run_103_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_0_0 : PLift (rest 104 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_0_0 : rest 104 0 0 = true := vizMemCalc_run_104_0_0.down
theorem row_104_0 : Rows 104 0 1 := single run_104_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_22_0 : PLift (cut 105 22 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_22_0 : cut 105 22 0 16 = true := vizMemCalc_run_105_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_22_1 : PLift (cut 105 22 16 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_22_1 : cut 105 22 16 3 = true := vizMemCalc_run_105_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_22_2 : PLift (cut 105 22 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_22_2 : cut 105 22 19 2 = true := vizMemCalc_run_105_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_22_3 : PLift (cut 105 22 21 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_22_3 : cut 105 22 21 5 = true := vizMemCalc_run_105_22_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_22_4 : PLift (rest 105 22 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_22_4 : rest 105 22 26 = true := vizMemCalc_run_105_22_4.down
theorem row_105_22 : Rows 105 22 23 := single (bind run_105_22_0 (bind run_105_22_1 (bind run_105_22_2 (bind run_105_22_3 run_105_22_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_89_0 : PLift (cut 105 89 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_89_0 : cut 105 89 0 12 = true := vizMemCalc_run_105_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_89_1 : PLift (cut 105 89 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_89_1 : cut 105 89 12 8 = true := vizMemCalc_run_105_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_89_2 : PLift (rest 105 89 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_89_2 : rest 105 89 20 = true := vizMemCalc_run_105_89_2.down
theorem row_105_89 : Rows 105 89 90 := single (bind run_105_89_0 (bind run_105_89_1 run_105_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_108_0 : PLift (rest 105 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_108_0 : rest 105 108 0 = true := vizMemCalc_run_105_108_0.down
theorem row_105_108 : Rows 105 108 109 := single run_105_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_112_5 : PLift (many 112 5 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_112_5 : many 112 5 5 = true := vizMemCalc_run_112_5.down
theorem row_112_5 : Rows 112 5 10 := block run_112_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_31_0 : PLift (cut 119 31 0 47 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_31_0 : cut 119 31 0 47 = true := vizMemCalc_run_119_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_31_1 : PLift (rest 119 31 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_31_1 : rest 119 31 47 = true := vizMemCalc_run_119_31_1.down
theorem row_119_31 : Rows 119 31 32 := single (bind run_119_31_0 run_119_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_9_0 : PLift (cut 120 9 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_120_9_0 : cut 120 9 0 3 = true := vizMemCalc_run_120_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_9_1 : PLift (rest 120 9 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_120_9_1 : rest 120 9 3 = true := vizMemCalc_run_120_9_1.down
theorem row_120_9 : Rows 120 9 10 := single (bind run_120_9_0 run_120_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_26_0 : PLift (rest 124 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_26_0 : rest 124 26 0 = true := vizMemCalc_run_124_26_0.down
theorem row_124_26 : Rows 124 26 27 := single run_124_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_44 : PLift (many 126 44 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_44 : many 126 44 6 = true := vizMemCalc_run_126_44.down
theorem row_126_44 : Rows 126 44 50 := block run_126_44

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_57_0 : PLift (rest 127 57 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_57_0 : rest 127 57 0 = true := vizMemCalc_run_127_57_0.down
theorem row_127_57 : Rows 127 57 58 := single run_127_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_26_0 : PLift (rest 129 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_26_0 : rest 129 26 0 = true := vizMemCalc_run_129_26_0.down
theorem row_129_26 : Rows 129 26 27 := single run_129_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_36_0 : PLift (cut 129 36 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_36_0 : cut 129 36 0 9 = true := vizMemCalc_run_129_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_36_1 : PLift (cut 129 36 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_36_1 : cut 129 36 9 8 = true := vizMemCalc_run_129_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_36_2 : PLift (cut 129 36 17 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_36_2 : cut 129 36 17 24 = true := vizMemCalc_run_129_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_36_3 : PLift (rest 129 36 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_36_3 : rest 129 36 41 = true := vizMemCalc_run_129_36_3.down
theorem row_129_36 : Rows 129 36 37 := single (bind run_129_36_0 (bind run_129_36_1 (bind run_129_36_2 run_129_36_3)))


end KTen.SupportBatch
