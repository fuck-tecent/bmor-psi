import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_5_0 : PLift (many 5 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_5_0 : many 5 0 3 = true := vizMemCalc_run_5_0.down
theorem row_5_0 : Rows 5 0 3 := block run_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_19_0 : PLift (cut 16 19 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_16_19_0 : cut 16 19 0 8 = true := vizMemCalc_run_16_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_19_1 : PLift (rest 16 19 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_16_19_1 : rest 16 19 8 = true := vizMemCalc_run_16_19_1.down
theorem row_16_19 : Rows 16 19 20 := single (bind run_16_19_0 run_16_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_4_0 : PLift (rest 17 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_17_4_0 : rest 17 4 0 = true := vizMemCalc_run_17_4_0.down
theorem row_17_4 : Rows 17 4 5 := single run_17_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_0 : PLift (many 22 0 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_22_0 : many 22 0 5 = true := vizMemCalc_run_22_0.down
theorem row_22_0 : Rows 22 0 5 := block run_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_40_0 : PLift (rest 25 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_40_0 : rest 25 40 0 = true := vizMemCalc_run_25_40_0.down
theorem row_25_40 : Rows 25 40 41 := single run_25_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_6_0 : PLift (rest 28 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_6_0 : rest 28 6 0 = true := vizMemCalc_run_28_6_0.down
theorem row_28_6 : Rows 28 6 7 := single run_28_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_87_0 : PLift (rest 46 87 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_87_0 : rest 46 87 0 = true := vizMemCalc_run_46_87_0.down
theorem row_46_87 : Rows 46 87 88 := single run_46_87_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_24_0 : PLift (cut 47 24 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_24_0 : cut 47 24 0 21 = true := vizMemCalc_run_47_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_24_1 : PLift (rest 47 24 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_24_1 : rest 47 24 21 = true := vizMemCalc_run_47_24_1.down
theorem row_47_24 : Rows 47 24 25 := single (bind run_47_24_0 run_47_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_31_0 : PLift (rest 47 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_31_0 : rest 47 31 0 = true := vizMemCalc_run_47_31_0.down
theorem row_47_31 : Rows 47 31 32 := single run_47_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_21_0 : PLift (cut 49 21 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_21_0 : cut 49 21 0 12 = true := vizMemCalc_run_49_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_21_1 : PLift (rest 49 21 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_21_1 : rest 49 21 12 = true := vizMemCalc_run_49_21_1.down
theorem row_49_21 : Rows 49 21 22 := single (bind run_49_21_0 run_49_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_95_0 : PLift (cut 49 95 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_95_0 : cut 49 95 0 6 = true := vizMemCalc_run_49_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_95_1 : PLift (rest 49 95 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_95_1 : rest 49 95 6 = true := vizMemCalc_run_49_95_1.down
theorem row_49_95 : Rows 49 95 96 := single (bind run_49_95_0 run_49_95_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_11_0 : PLift (cut 50 11 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_11_0 : cut 50 11 0 10 = true := vizMemCalc_run_50_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_11_1 : PLift (cut 50 11 10 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_11_1 : cut 50 11 10 15 = true := vizMemCalc_run_50_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_11_2 : PLift (rest 50 11 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_11_2 : rest 50 11 25 = true := vizMemCalc_run_50_11_2.down
theorem row_50_11 : Rows 50 11 12 := single (bind run_50_11_0 (bind run_50_11_1 run_50_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_54_0 : PLift (cut 50 54 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_54_0 : cut 50 54 0 29 = true := vizMemCalc_run_50_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_54_1 : PLift (rest 50 54 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_54_1 : rest 50 54 29 = true := vizMemCalc_run_50_54_1.down
theorem row_50_54 : Rows 50 54 55 := single (bind run_50_54_0 run_50_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_115 : PLift (many 50 115 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_50_115 : many 50 115 2 = true := vizMemCalc_run_50_115.down
theorem row_50_115 : Rows 50 115 117 := block run_50_115

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_36_0 : PLift (cut 52 36 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_36_0 : cut 52 36 0 17 = true := vizMemCalc_run_52_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_36_1 : PLift (cut 52 36 17 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_36_1 : cut 52 36 17 8 = true := vizMemCalc_run_52_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_36_2 : PLift (cut 52 36 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_36_2 : cut 52 36 25 4 = true := vizMemCalc_run_52_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_36_3 : PLift (cut 52 36 29 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_36_3 : cut 52 36 29 1 = true := vizMemCalc_run_52_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_36_4 : PLift (rest 52 36 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_36_4 : rest 52 36 30 = true := vizMemCalc_run_52_36_4.down
theorem row_52_36 : Rows 52 36 37 := single (bind run_52_36_0 (bind run_52_36_1 (bind run_52_36_2 (bind run_52_36_3 run_52_36_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_78_0 : PLift (cut 52 78 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_78_0 : cut 52 78 0 13 = true := vizMemCalc_run_52_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_78_1 : PLift (cut 52 78 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_78_1 : cut 52 78 13 11 = true := vizMemCalc_run_52_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_78_2 : PLift (rest 52 78 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_78_2 : rest 52 78 24 = true := vizMemCalc_run_52_78_2.down
theorem row_52_78 : Rows 52 78 79 := single (bind run_52_78_0 (bind run_52_78_1 run_52_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_79_0 : PLift (cut 52 79 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_79_0 : cut 52 79 0 5 = true := vizMemCalc_run_52_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_79_1 : PLift (cut 52 79 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_79_1 : cut 52 79 5 5 = true := vizMemCalc_run_52_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_79_2 : PLift (cut 52 79 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_79_2 : cut 52 79 10 6 = true := vizMemCalc_run_52_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_79_3 : PLift (cut 52 79 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_79_3 : cut 52 79 16 4 = true := vizMemCalc_run_52_79_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_79_4 : PLift (rest 52 79 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_79_4 : rest 52 79 20 = true := vizMemCalc_run_52_79_4.down
theorem row_52_79 : Rows 52 79 80 := single (bind run_52_79_0 (bind run_52_79_1 (bind run_52_79_2 (bind run_52_79_3 run_52_79_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_8_0 : PLift (rest 58 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_8_0 : rest 58 8 0 = true := vizMemCalc_run_58_8_0.down
theorem row_58_8 : Rows 58 8 9 := single run_58_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_79_0 : PLift (rest 58 79 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_79_0 : rest 58 79 0 = true := vizMemCalc_run_58_79_0.down
theorem row_58_79 : Rows 58 79 80 := single run_58_79_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_11_0 : PLift (cut 59 11 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_11_0 : cut 59 11 0 9 = true := vizMemCalc_run_59_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_11_1 : PLift (cut 59 11 9 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_11_1 : cut 59 11 9 17 = true := vizMemCalc_run_59_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_11_2 : PLift (cut 59 11 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_11_2 : cut 59 11 26 4 = true := vizMemCalc_run_59_11_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_11_3 : PLift (cut 59 11 30 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_11_3 : cut 59 11 30 1 = true := vizMemCalc_run_59_11_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_11_4 : PLift (rest 59 11 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_11_4 : rest 59 11 31 = true := vizMemCalc_run_59_11_4.down
theorem row_59_11 : Rows 59 11 12 := single (bind run_59_11_0 (bind run_59_11_1 (bind run_59_11_2 (bind run_59_11_3 run_59_11_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_75_0 : PLift (rest 59 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_75_0 : rest 59 75 0 = true := vizMemCalc_run_59_75_0.down
theorem row_59_75 : Rows 59 75 76 := single run_59_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_37 : PLift (many 60 37 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_37 : many 60 37 2 = true := vizMemCalc_run_60_37.down
theorem row_60_37 : Rows 60 37 39 := block run_60_37

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_64_32 : PLift (many 64 32 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_64_32 : many 64 32 6 = true := vizMemCalc_run_64_32.down
theorem row_64_32 : Rows 64 32 38 := block run_64_32

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_1 : PLift (many 66 1 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_1 : many 66 1 3 = true := vizMemCalc_run_66_1.down
theorem row_66_1 : Rows 66 1 4 := block run_66_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_97_0 : PLift (rest 69 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_97_0 : rest 69 97 0 = true := vizMemCalc_run_69_97_0.down
theorem row_69_97 : Rows 69 97 98 := single run_69_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_2_0 : PLift (rest 70 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_2_0 : rest 70 2 0 = true := vizMemCalc_run_70_2_0.down
theorem row_70_2 : Rows 70 2 3 := single run_70_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_77_0 : PLift (rest 70 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_77_0 : rest 70 77 0 = true := vizMemCalc_run_70_77_0.down
theorem row_70_77 : Rows 70 77 78 := single run_70_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_103_0 : PLift (rest 70 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_103_0 : rest 70 103 0 = true := vizMemCalc_run_70_103_0.down
theorem row_70_103 : Rows 70 103 104 := single run_70_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_26_0 : PLift (cut 71 26 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_26_0 : cut 71 26 0 8 = true := vizMemCalc_run_71_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_26_1 : PLift (cut 71 26 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_26_1 : cut 71 26 8 6 = true := vizMemCalc_run_71_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_26_2 : PLift (cut 71 26 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_26_2 : cut 71 26 14 13 = true := vizMemCalc_run_71_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_26_3 : PLift (rest 71 26 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_26_3 : rest 71 26 27 = true := vizMemCalc_run_71_26_3.down
theorem row_71_26 : Rows 71 26 27 := single (bind run_71_26_0 (bind run_71_26_1 (bind run_71_26_2 run_71_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_82_0 : PLift (cut 71 82 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_82_0 : cut 71 82 0 5 = true := vizMemCalc_run_71_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_82_1 : PLift (cut 71 82 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_82_1 : cut 71 82 5 2 = true := vizMemCalc_run_71_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_82_2 : PLift (cut 71 82 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_82_2 : cut 71 82 7 2 = true := vizMemCalc_run_71_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_82_3 : PLift (cut 71 82 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_82_3 : cut 71 82 9 2 = true := vizMemCalc_run_71_82_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_82_4 : PLift (cut 71 82 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_82_4 : cut 71 82 11 6 = true := vizMemCalc_run_71_82_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_82_5 : PLift (cut 71 82 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_82_5 : cut 71 82 17 3 = true := vizMemCalc_run_71_82_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_82_6 : PLift (rest 71 82 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_82_6 : rest 71 82 20 = true := vizMemCalc_run_71_82_6.down
theorem row_71_82 : Rows 71 82 83 := single (bind run_71_82_0 (bind run_71_82_1 (bind run_71_82_2 (bind run_71_82_3 (bind run_71_82_4 (bind run_71_82_5 run_71_82_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_10_0 : PLift (cut 72 10 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_10_0 : cut 72 10 0 17 = true := vizMemCalc_run_72_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_10_1 : PLift (rest 72 10 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_10_1 : rest 72 10 17 = true := vizMemCalc_run_72_10_1.down
theorem row_72_10 : Rows 72 10 11 := single (bind run_72_10_0 run_72_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_109_0 : PLift (rest 72 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_109_0 : rest 72 109 0 = true := vizMemCalc_run_72_109_0.down
theorem row_72_109 : Rows 72 109 110 := single run_72_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_31_0 : PLift (cut 73 31 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_31_0 : cut 73 31 0 33 = true := vizMemCalc_run_73_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_31_1 : PLift (rest 73 31 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_31_1 : rest 73 31 33 = true := vizMemCalc_run_73_31_1.down
theorem row_73_31 : Rows 73 31 32 := single (bind run_73_31_0 run_73_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_12_0 : PLift (cut 74 12 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_12_0 : cut 74 12 0 28 = true := vizMemCalc_run_74_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_12_1 : PLift (cut 74 12 28 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_12_1 : cut 74 12 28 11 = true := vizMemCalc_run_74_12_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_12_2 : PLift (rest 74 12 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_12_2 : rest 74 12 39 = true := vizMemCalc_run_74_12_2.down
theorem row_74_12 : Rows 74 12 13 := single (bind run_74_12_0 (bind run_74_12_1 run_74_12_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_29_0 : PLift (cut 75 29 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_29_0 : cut 75 29 0 21 = true := vizMemCalc_run_75_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_29_1 : PLift (rest 75 29 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_29_1 : rest 75 29 21 = true := vizMemCalc_run_75_29_1.down
theorem row_75_29 : Rows 75 29 30 := single (bind run_75_29_0 run_75_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_76_0 : PLift (rest 75 76 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_76_0 : rest 75 76 0 = true := vizMemCalc_run_75_76_0.down
theorem row_75_76 : Rows 75 76 77 := single run_75_76_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_52_0 : PLift (cut 76 52 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_52_0 : cut 76 52 0 30 = true := vizMemCalc_run_76_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_52_1 : PLift (cut 76 52 30 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_52_1 : cut 76 52 30 9 = true := vizMemCalc_run_76_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_52_2 : PLift (rest 76 52 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_52_2 : rest 76 52 39 = true := vizMemCalc_run_76_52_2.down
theorem row_76_52 : Rows 76 52 53 := single (bind run_76_52_0 (bind run_76_52_1 run_76_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_60_0 : PLift (cut 76 60 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_60_0 : cut 76 60 0 27 = true := vizMemCalc_run_76_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_60_1 : PLift (cut 76 60 27 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_60_1 : cut 76 60 27 14 = true := vizMemCalc_run_76_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_60_2 : PLift (rest 76 60 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_60_2 : rest 76 60 41 = true := vizMemCalc_run_76_60_2.down
theorem row_76_60 : Rows 76 60 61 := single (bind run_76_60_0 (bind run_76_60_1 run_76_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_75_0 : PLift (cut 76 75 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_75_0 : cut 76 75 0 8 = true := vizMemCalc_run_76_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_75_1 : PLift (cut 76 75 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_75_1 : cut 76 75 8 9 = true := vizMemCalc_run_76_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_75_2 : PLift (cut 76 75 17 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_75_2 : cut 76 75 17 7 = true := vizMemCalc_run_76_75_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_75_3 : PLift (cut 76 75 24 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_75_3 : cut 76 75 24 3 = true := vizMemCalc_run_76_75_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_75_4 : PLift (rest 76 75 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_75_4 : rest 76 75 27 = true := vizMemCalc_run_76_75_4.down
theorem row_76_75 : Rows 76 75 76 := single (bind run_76_75_0 (bind run_76_75_1 (bind run_76_75_2 (bind run_76_75_3 run_76_75_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_120_0 : PLift (cut 76 120 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_120_0 : cut 76 120 0 6 = true := vizMemCalc_run_76_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_120_1 : PLift (cut 76 120 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_120_1 : cut 76 120 6 3 = true := vizMemCalc_run_76_120_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_120_2 : PLift (rest 76 120 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_120_2 : rest 76 120 9 = true := vizMemCalc_run_76_120_2.down
theorem row_76_120 : Rows 76 120 121 := single (bind run_76_120_0 (bind run_76_120_1 run_76_120_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_21 : PLift (many 77 21 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_21 : many 77 21 2 = true := vizMemCalc_run_77_21.down
theorem row_77_21 : Rows 77 21 23 := block run_77_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_50_0 : PLift (cut 82 50 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_50_0 : cut 82 50 0 21 = true := vizMemCalc_run_82_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_50_1 : PLift (cut 82 50 21 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_50_1 : cut 82 50 21 2 = true := vizMemCalc_run_82_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_50_2 : PLift (cut 82 50 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_50_2 : cut 82 50 23 5 = true := vizMemCalc_run_82_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_50_3 : PLift (rest 82 50 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_50_3 : rest 82 50 28 = true := vizMemCalc_run_82_50_3.down
theorem row_82_50 : Rows 82 50 51 := single (bind run_82_50_0 (bind run_82_50_1 (bind run_82_50_2 run_82_50_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_55_0 : PLift (cut 82 55 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_55_0 : cut 82 55 0 21 = true := vizMemCalc_run_82_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_55_1 : PLift (rest 82 55 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_55_1 : rest 82 55 21 = true := vizMemCalc_run_82_55_1.down
theorem row_82_55 : Rows 82 55 56 := single (bind run_82_55_0 run_82_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_61_0 : PLift (cut 82 61 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_61_0 : cut 82 61 0 33 = true := vizMemCalc_run_82_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_61_1 : PLift (rest 82 61 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_61_1 : rest 82 61 33 = true := vizMemCalc_run_82_61_1.down
theorem row_82_61 : Rows 82 61 62 := single (bind run_82_61_0 run_82_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_14_0 : PLift (cut 85 14 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_14_0 : cut 85 14 0 4 = true := vizMemCalc_run_85_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_14_1 : PLift (cut 85 14 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_14_1 : cut 85 14 4 2 = true := vizMemCalc_run_85_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_14_2 : PLift (rest 85 14 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_14_2 : rest 85 14 6 = true := vizMemCalc_run_85_14_2.down
theorem row_85_14 : Rows 85 14 15 := single (bind run_85_14_0 (bind run_85_14_1 run_85_14_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_33_0 : PLift (cut 85 33 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_33_0 : cut 85 33 0 7 = true := vizMemCalc_run_85_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_33_1 : PLift (rest 85 33 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_33_1 : rest 85 33 7 = true := vizMemCalc_run_85_33_1.down
theorem row_85_33 : Rows 85 33 34 := single (bind run_85_33_0 run_85_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_34_0 : PLift (cut 87 34 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_34_0 : cut 87 34 0 15 = true := vizMemCalc_run_87_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_34_1 : PLift (cut 87 34 15 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_34_1 : cut 87 34 15 12 = true := vizMemCalc_run_87_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_34_2 : PLift (cut 87 34 27 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_34_2 : cut 87 34 27 2 = true := vizMemCalc_run_87_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_34_3 : PLift (rest 87 34 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_34_3 : rest 87 34 29 = true := vizMemCalc_run_87_34_3.down
theorem row_87_34 : Rows 87 34 35 := single (bind run_87_34_0 (bind run_87_34_1 (bind run_87_34_2 run_87_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_74_0 : PLift (cut 88 74 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_74_0 : cut 88 74 0 6 = true := vizMemCalc_run_88_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_74_1 : PLift (rest 88 74 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_74_1 : rest 88 74 6 = true := vizMemCalc_run_88_74_1.down
theorem row_88_74 : Rows 88 74 75 := single (bind run_88_74_0 run_88_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_97_0 : PLift (cut 88 97 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_97_0 : cut 88 97 0 7 = true := vizMemCalc_run_88_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_97_1 : PLift (rest 88 97 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_97_1 : rest 88 97 7 = true := vizMemCalc_run_88_97_1.down
theorem row_88_97 : Rows 88 97 98 := single (bind run_88_97_0 run_88_97_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_48_0 : PLift (cut 89 48 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_48_0 : cut 89 48 0 21 = true := vizMemCalc_run_89_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_48_1 : PLift (cut 89 48 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_48_1 : cut 89 48 21 3 = true := vizMemCalc_run_89_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_48_2 : PLift (cut 89 48 24 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_48_2 : cut 89 48 24 1 = true := vizMemCalc_run_89_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_48_3 : PLift (cut 89 48 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_48_3 : cut 89 48 25 1 = true := vizMemCalc_run_89_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_48_4 : PLift (rest 89 48 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_48_4 : rest 89 48 26 = true := vizMemCalc_run_89_48_4.down
theorem row_89_48 : Rows 89 48 49 := single (bind run_89_48_0 (bind run_89_48_1 (bind run_89_48_2 (bind run_89_48_3 run_89_48_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_72_0 : PLift (rest 89 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_72_0 : rest 89 72 0 = true := vizMemCalc_run_89_72_0.down
theorem row_89_72 : Rows 89 72 73 := single run_89_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_102_0 : PLift (rest 89 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_102_0 : rest 89 102 0 = true := vizMemCalc_run_89_102_0.down
theorem row_89_102 : Rows 89 102 103 := single run_89_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_104_0 : PLift (cut 89 104 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_104_0 : cut 89 104 0 9 = true := vizMemCalc_run_89_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_104_1 : PLift (rest 89 104 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_104_1 : rest 89 104 9 = true := vizMemCalc_run_89_104_1.down
theorem row_89_104 : Rows 89 104 105 := single (bind run_89_104_0 run_89_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_68_0 : PLift (rest 90 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_68_0 : rest 90 68 0 = true := vizMemCalc_run_90_68_0.down
theorem row_90_68 : Rows 90 68 69 := single run_90_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_18_0 : PLift (cut 93 18 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_93_18_0 : cut 93 18 0 2 = true := vizMemCalc_run_93_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_18_1 : PLift (rest 93 18 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_18_1 : rest 93 18 2 = true := vizMemCalc_run_93_18_1.down
theorem row_93_18 : Rows 93 18 19 := single (bind run_93_18_0 run_93_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_51_0 : PLift (cut 97 51 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_51_0 : cut 97 51 0 20 = true := vizMemCalc_run_97_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_51_1 : PLift (cut 97 51 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_51_1 : cut 97 51 20 9 = true := vizMemCalc_run_97_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_51_2 : PLift (rest 97 51 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_51_2 : rest 97 51 29 = true := vizMemCalc_run_97_51_2.down
theorem row_97_51 : Rows 97 51 52 := single (bind run_97_51_0 (bind run_97_51_1 run_97_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_30_0 : PLift (rest 98 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_30_0 : rest 98 30 0 = true := vizMemCalc_run_98_30_0.down
theorem row_98_30 : Rows 98 30 31 := single run_98_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_19_0 : PLift (cut 100 19 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_19_0 : cut 100 19 0 7 = true := vizMemCalc_run_100_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_19_1 : PLift (rest 100 19 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_19_1 : rest 100 19 7 = true := vizMemCalc_run_100_19_1.down
theorem row_100_19 : Rows 100 19 20 := single (bind run_100_19_0 run_100_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_37_0 : PLift (cut 100 37 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_37_0 : cut 100 37 0 10 = true := vizMemCalc_run_100_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_37_1 : PLift (rest 100 37 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_37_1 : rest 100 37 10 = true := vizMemCalc_run_100_37_1.down
theorem row_100_37 : Rows 100 37 38 := single (bind run_100_37_0 run_100_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_107_0 : PLift (cut 101 107 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_107_0 : cut 101 107 0 7 = true := vizMemCalc_run_101_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_107_1 : PLift (rest 101 107 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_107_1 : rest 101 107 7 = true := vizMemCalc_run_101_107_1.down
theorem row_101_107 : Rows 101 107 108 := single (bind run_101_107_0 run_101_107_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_74_0 : PLift (cut 103 74 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_74_0 : cut 103 74 0 11 = true := vizMemCalc_run_103_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_74_1 : PLift (rest 103 74 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_74_1 : rest 103 74 11 = true := vizMemCalc_run_103_74_1.down
theorem row_103_74 : Rows 103 74 75 := single (bind run_103_74_0 run_103_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_0 : PLift (cut 105 30 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_30_0 : cut 105 30 0 1 = true := vizMemCalc_run_105_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_1 : PLift (cut 105 30 1 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_30_1 : cut 105 30 1 8 = true := vizMemCalc_run_105_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_2 : PLift (cut 105 30 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_30_2 : cut 105 30 9 1 = true := vizMemCalc_run_105_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_3 : PLift (cut 105 30 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_30_3 : cut 105 30 10 4 = true := vizMemCalc_run_105_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_4 : PLift (cut 105 30 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_30_4 : cut 105 30 14 4 = true := vizMemCalc_run_105_30_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_5 : PLift (cut 105 30 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_30_5 : cut 105 30 18 11 = true := vizMemCalc_run_105_30_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_6 : PLift (cut 105 30 29 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_30_6 : cut 105 30 29 9 = true := vizMemCalc_run_105_30_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_30_7 : PLift (rest 105 30 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_30_7 : rest 105 30 38 = true := vizMemCalc_run_105_30_7.down
theorem row_105_30 : Rows 105 30 31 := single (bind run_105_30_0 (bind run_105_30_1 (bind run_105_30_2 (bind run_105_30_3 (bind run_105_30_4 (bind run_105_30_5 (bind run_105_30_6 run_105_30_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_59_0 : PLift (cut 105 59 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_59_0 : cut 105 59 0 28 = true := vizMemCalc_run_105_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_59_1 : PLift (cut 105 59 28 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_59_1 : cut 105 59 28 18 = true := vizMemCalc_run_105_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_59_2 : PLift (rest 105 59 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_59_2 : rest 105 59 46 = true := vizMemCalc_run_105_59_2.down
theorem row_105_59 : Rows 105 59 60 := single (bind run_105_59_0 (bind run_105_59_1 run_105_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_119_0 : PLift (cut 105 119 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_119_0 : cut 105 119 0 9 = true := vizMemCalc_run_105_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_119_1 : PLift (cut 105 119 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_119_1 : cut 105 119 9 3 = true := vizMemCalc_run_105_119_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_119_2 : PLift (rest 105 119 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_119_2 : rest 105 119 12 = true := vizMemCalc_run_105_119_2.down
theorem row_105_119 : Rows 105 119 120 := single (bind run_105_119_0 (bind run_105_119_1 run_105_119_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_33_0 : PLift (rest 109 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_33_0 : rest 109 33 0 = true := vizMemCalc_run_109_33_0.down
theorem row_109_33 : Rows 109 33 34 := single run_109_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_20_0 : PLift (rest 113 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_20_0 : rest 113 20 0 = true := vizMemCalc_run_113_20_0.down
theorem row_113_20 : Rows 113 20 21 := single run_113_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_54_0 : PLift (cut 118 54 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_54_0 : cut 118 54 0 37 = true := vizMemCalc_run_118_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_54_1 : PLift (rest 118 54 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_54_1 : rest 118 54 37 = true := vizMemCalc_run_118_54_1.down
theorem row_118_54 : Rows 118 54 55 := single (bind run_118_54_0 run_118_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_59_0 : PLift (cut 119 59 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_59_0 : cut 119 59 0 11 = true := vizMemCalc_run_119_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_59_1 : PLift (cut 119 59 11 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_59_1 : cut 119 59 11 16 = true := vizMemCalc_run_119_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_59_2 : PLift (cut 119 59 27 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_59_2 : cut 119 59 27 13 = true := vizMemCalc_run_119_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_59_3 : PLift (rest 119 59 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_59_3 : rest 119 59 40 = true := vizMemCalc_run_119_59_3.down
theorem row_119_59 : Rows 119 59 60 := single (bind run_119_59_0 (bind run_119_59_1 (bind run_119_59_2 run_119_59_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_73_0 : PLift (rest 119 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_73_0 : rest 119 73 0 = true := vizMemCalc_run_119_73_0.down
theorem row_119_73 : Rows 119 73 74 := single run_119_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_90_0 : PLift (cut 119 90 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_90_0 : cut 119 90 0 13 = true := vizMemCalc_run_119_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_90_1 : PLift (cut 119 90 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_90_1 : cut 119 90 13 4 = true := vizMemCalc_run_119_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_90_2 : PLift (rest 119 90 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_90_2 : rest 119 90 17 = true := vizMemCalc_run_119_90_2.down
theorem row_119_90 : Rows 119 90 91 := single (bind run_119_90_0 (bind run_119_90_1 run_119_90_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_6_0 : PLift (rest 121 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_6_0 : rest 121 6 0 = true := vizMemCalc_run_121_6_0.down
theorem row_121_6 : Rows 121 6 7 := single run_121_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_16_0 : PLift (rest 122 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_16_0 : rest 122 16 0 = true := vizMemCalc_run_122_16_0.down
theorem row_122_16 : Rows 122 16 17 := single run_122_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_45_0 : PLift (cut 122 45 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_45_0 : cut 122 45 0 10 = true := vizMemCalc_run_122_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_45_1 : PLift (cut 122 45 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_45_1 : cut 122 45 10 5 = true := vizMemCalc_run_122_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_45_2 : PLift (rest 122 45 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_45_2 : rest 122 45 15 = true := vizMemCalc_run_122_45_2.down
theorem row_122_45 : Rows 122 45 46 := single (bind run_122_45_0 (bind run_122_45_1 run_122_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_4_0 : PLift (rest 123 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_4_0 : rest 123 4 0 = true := vizMemCalc_run_123_4_0.down
theorem row_123_4 : Rows 123 4 5 := single run_123_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_102_0 : PLift (cut 125 102 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_102_0 : cut 125 102 0 8 = true := vizMemCalc_run_125_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_102_1 : PLift (rest 125 102 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_102_1 : rest 125 102 8 = true := vizMemCalc_run_125_102_1.down
theorem row_125_102 : Rows 125 102 103 := single (bind run_125_102_0 run_125_102_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_7_0 : PLift (cut 127 7 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_7_0 : cut 127 7 0 10 = true := vizMemCalc_run_127_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_7_1 : PLift (rest 127 7 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_7_1 : rest 127 7 10 = true := vizMemCalc_run_127_7_1.down
theorem row_127_7 : Rows 127 7 8 := single (bind run_127_7_0 run_127_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_61_0 : PLift (cut 129 61 0 44 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_61_0 : cut 129 61 0 44 = true := vizMemCalc_run_129_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_61_1 : PLift (rest 129 61 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_61_1 : rest 129 61 44 = true := vizMemCalc_run_129_61_1.down
theorem row_129_61 : Rows 129 61 62 := single (bind run_129_61_0 run_129_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_76_0 : PLift (cut 129 76 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_76_0 : cut 129 76 0 14 = true := vizMemCalc_run_129_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_76_1 : PLift (cut 129 76 14 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_76_1 : cut 129 76 14 9 = true := vizMemCalc_run_129_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_76_2 : PLift (rest 129 76 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_76_2 : rest 129 76 23 = true := vizMemCalc_run_129_76_2.down
theorem row_129_76 : Rows 129 76 77 := single (bind run_129_76_0 (bind run_129_76_1 run_129_76_2))


end KTen.SupportBatch
