import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_14 : PLift (many 17 14 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_17_14 : many 17 14 3 = true := vizMemCalc_run_17_14.down
theorem row_17_14 : Rows 17 14 17 := block run_17_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_2 : PLift (many 23 2 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_2 : many 23 2 5 = true := vizMemCalc_run_23_2.down
theorem row_23_2 : Rows 23 2 7 := block run_23_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_19_0 : PLift (rest 25 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_19_0 : rest 25 19 0 = true := vizMemCalc_run_25_19_0.down
theorem row_25_19 : Rows 25 19 20 := single run_25_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_12 : PLift (many 27 12 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_12 : many 27 12 3 = true := vizMemCalc_run_27_12.down
theorem row_27_12 : Rows 27 12 15 := block run_27_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_41_0 : PLift (cut 27 41 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_41_0 : cut 27 41 0 25 = true := vizMemCalc_run_27_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_41_1 : PLift (rest 27 41 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_41_1 : rest 27 41 25 = true := vizMemCalc_run_27_41_1.down
theorem row_27_41 : Rows 27 41 42 := single (bind run_27_41_0 run_27_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_6_0 : PLift (rest 44 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_44_6_0 : rest 44 6 0 = true := vizMemCalc_run_44_6_0.down
theorem row_44_6 : Rows 44 6 7 := single run_44_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_29_0 : PLift (rest 44 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_44_29_0 : rest 44 29 0 = true := vizMemCalc_run_44_29_0.down
theorem row_44_29 : Rows 44 29 30 := single run_44_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_36_0 : PLift (cut 47 36 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_36_0 : cut 47 36 0 6 = true := vizMemCalc_run_47_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_36_1 : PLift (cut 47 36 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_36_1 : cut 47 36 6 6 = true := vizMemCalc_run_47_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_36_2 : PLift (cut 47 36 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_36_2 : cut 47 36 12 3 = true := vizMemCalc_run_47_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_36_3 : PLift (cut 47 36 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_36_3 : cut 47 36 15 6 = true := vizMemCalc_run_47_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_36_4 : PLift (cut 47 36 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_36_4 : cut 47 36 21 6 = true := vizMemCalc_run_47_36_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_36_5 : PLift (rest 47 36 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_36_5 : rest 47 36 27 = true := vizMemCalc_run_47_36_5.down
theorem row_47_36 : Rows 47 36 37 := single (bind run_47_36_0 (bind run_47_36_1 (bind run_47_36_2 (bind run_47_36_3 (bind run_47_36_4 run_47_36_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_8_0 : PLift (rest 48 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_8_0 : rest 48 8 0 = true := vizMemCalc_run_48_8_0.down
theorem row_48_8 : Rows 48 8 9 := single run_48_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_16_0 : PLift (cut 48 16 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_16_0 : cut 48 16 0 23 = true := vizMemCalc_run_48_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_16_1 : PLift (rest 48 16 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_16_1 : rest 48 16 23 = true := vizMemCalc_run_48_16_1.down
theorem row_48_16 : Rows 48 16 17 := single (bind run_48_16_0 run_48_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_19_0 : PLift (rest 49 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_19_0 : rest 49 19 0 = true := vizMemCalc_run_49_19_0.down
theorem row_49_19 : Rows 49 19 20 := single run_49_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_0_0 : PLift (rest 50 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_0_0 : rest 50 0 0 = true := vizMemCalc_run_50_0_0.down
theorem row_50_0 : Rows 50 0 1 := single run_50_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_66_0 : PLift (cut 50 66 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_66_0 : cut 50 66 0 17 = true := vizMemCalc_run_50_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_66_1 : PLift (rest 50 66 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_66_1 : rest 50 66 17 = true := vizMemCalc_run_50_66_1.down
theorem row_50_66 : Rows 50 66 67 := single (bind run_50_66_0 run_50_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_125_0 : PLift (rest 50 125 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_125_0 : rest 50 125 0 = true := vizMemCalc_run_50_125_0.down
theorem row_50_125 : Rows 50 125 126 := single run_50_125_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_128_0 : PLift (cut 50 128 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_128_0 : cut 50 128 0 3 = true := vizMemCalc_run_50_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_128_1 : PLift (cut 50 128 3 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_128_1 : cut 50 128 3 4 = true := vizMemCalc_run_50_128_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_128_2 : PLift (cut 50 128 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_128_2 : cut 50 128 7 2 = true := vizMemCalc_run_50_128_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_128_3 : PLift (rest 50 128 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_128_3 : rest 50 128 9 = true := vizMemCalc_run_50_128_3.down
theorem row_50_128 : Rows 50 128 129 := single (bind run_50_128_0 (bind run_50_128_1 (bind run_50_128_2 run_50_128_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_61_0 : PLift (cut 51 61 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_61_0 : cut 51 61 0 20 = true := vizMemCalc_run_51_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_61_1 : PLift (rest 51 61 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_61_1 : rest 51 61 20 = true := vizMemCalc_run_51_61_1.down
theorem row_51_61 : Rows 51 61 62 := single (bind run_51_61_0 run_51_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_0 : PLift (cut 52 51 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_51_0 : cut 52 51 0 19 = true := vizMemCalc_run_52_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_1 : PLift (cut 52 51 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_51_1 : cut 52 51 19 7 = true := vizMemCalc_run_52_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_2 : PLift (cut 52 51 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_51_2 : cut 52 51 26 5 = true := vizMemCalc_run_52_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_3 : PLift (cut 52 51 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_51_3 : cut 52 51 31 1 = true := vizMemCalc_run_52_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_4 : PLift (cut 52 51 32 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_51_4 : cut 52 51 32 5 = true := vizMemCalc_run_52_51_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_5 : PLift (cut 52 51 37 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_51_5 : cut 52 51 37 5 = true := vizMemCalc_run_52_51_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_6 : PLift (cut 52 51 42 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_51_6 : cut 52 51 42 3 = true := vizMemCalc_run_52_51_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_51_7 : PLift (rest 52 51 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_51_7 : rest 52 51 45 = true := vizMemCalc_run_52_51_7.down
theorem row_52_51 : Rows 52 51 52 := single (bind run_52_51_0 (bind run_52_51_1 (bind run_52_51_2 (bind run_52_51_3 (bind run_52_51_4 (bind run_52_51_5 (bind run_52_51_6 run_52_51_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_84_0 : PLift (rest 54 84 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_84_0 : rest 54 84 0 = true := vizMemCalc_run_54_84_0.down
theorem row_54_84 : Rows 54 84 85 := single run_54_84_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_60_0 : PLift (cut 58 60 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_60_0 : cut 58 60 0 19 = true := vizMemCalc_run_58_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_60_1 : PLift (cut 58 60 19 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_60_1 : cut 58 60 19 12 = true := vizMemCalc_run_58_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_60_2 : PLift (cut 58 60 31 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_60_2 : cut 58 60 31 8 = true := vizMemCalc_run_58_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_60_3 : PLift (rest 58 60 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_60_3 : rest 58 60 39 = true := vizMemCalc_run_58_60_3.down
theorem row_58_60 : Rows 58 60 61 := single (bind run_58_60_0 (bind run_58_60_1 (bind run_58_60_2 run_58_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_14_0 : PLift (cut 59 14 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_14_0 : cut 59 14 0 32 = true := vizMemCalc_run_59_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_14_1 : PLift (rest 59 14 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_14_1 : rest 59 14 32 = true := vizMemCalc_run_59_14_1.down
theorem row_59_14 : Rows 59 14 15 := single (bind run_59_14_0 run_59_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_44_0 : PLift (cut 59 44 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_44_0 : cut 59 44 0 15 = true := vizMemCalc_run_59_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_44_1 : PLift (cut 59 44 15 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_44_1 : cut 59 44 15 8 = true := vizMemCalc_run_59_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_44_2 : PLift (cut 59 44 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_44_2 : cut 59 44 23 9 = true := vizMemCalc_run_59_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_44_3 : PLift (cut 59 44 32 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_44_3 : cut 59 44 32 4 = true := vizMemCalc_run_59_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_44_4 : PLift (cut 59 44 36 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_44_4 : cut 59 44 36 3 = true := vizMemCalc_run_59_44_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_44_5 : PLift (rest 59 44 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_44_5 : rest 59 44 39 = true := vizMemCalc_run_59_44_5.down
theorem row_59_44 : Rows 59 44 45 := single (bind run_59_44_0 (bind run_59_44_1 (bind run_59_44_2 (bind run_59_44_3 (bind run_59_44_4 run_59_44_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_48_0 : PLift (cut 59 48 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_48_0 : cut 59 48 0 30 = true := vizMemCalc_run_59_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_48_1 : PLift (rest 59 48 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_48_1 : rest 59 48 30 = true := vizMemCalc_run_59_48_1.down
theorem row_59_48 : Rows 59 48 49 := single (bind run_59_48_0 run_59_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_93 : PLift (many 59 93 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_59_93 : many 59 93 2 = true := vizMemCalc_run_59_93.down
theorem row_59_93 : Rows 59 93 95 := block run_59_93

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_124_0 : PLift (cut 59 124 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_124_0 : cut 59 124 0 11 = true := vizMemCalc_run_59_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_124_1 : PLift (rest 59 124 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_124_1 : rest 59 124 11 = true := vizMemCalc_run_59_124_1.down
theorem row_59_124 : Rows 59 124 125 := single (bind run_59_124_0 run_59_124_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_64_0 : PLift (cut 63 64 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_64_0 : cut 63 64 0 4 = true := vizMemCalc_run_63_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_64_1 : PLift (rest 63 64 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_64_1 : rest 63 64 4 = true := vizMemCalc_run_63_64_1.down
theorem row_63_64 : Rows 63 64 65 := single (bind run_63_64_0 run_63_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_53_0 : PLift (rest 67 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_53_0 : rest 67 53 0 = true := vizMemCalc_run_67_53_0.down
theorem row_67_53 : Rows 67 53 54 := single run_67_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_21_0 : PLift (cut 69 21 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_21_0 : cut 69 21 0 23 = true := vizMemCalc_run_69_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_21_1 : PLift (rest 69 21 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_21_1 : rest 69 21 23 = true := vizMemCalc_run_69_21_1.down
theorem row_69_21 : Rows 69 21 22 := single (bind run_69_21_0 run_69_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_46_0 : PLift (cut 70 46 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_46_0 : cut 70 46 0 19 = true := vizMemCalc_run_70_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_46_1 : PLift (cut 70 46 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_46_1 : cut 70 46 19 5 = true := vizMemCalc_run_70_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_46_2 : PLift (cut 70 46 24 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_46_2 : cut 70 46 24 10 = true := vizMemCalc_run_70_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_46_3 : PLift (rest 70 46 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_46_3 : rest 70 46 34 = true := vizMemCalc_run_70_46_3.down
theorem row_70_46 : Rows 70 46 47 := single (bind run_70_46_0 (bind run_70_46_1 (bind run_70_46_2 run_70_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_109_0 : PLift (rest 70 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_109_0 : rest 70 109 0 = true := vizMemCalc_run_70_109_0.down
theorem row_70_109 : Rows 70 109 110 := single run_70_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_101 : PLift (many 71 101 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_101 : many 71 101 2 = true := vizMemCalc_run_71_101.down
theorem row_71_101 : Rows 71 101 103 := block run_71_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_79_0 : PLift (cut 72 79 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_79_0 : cut 72 79 0 9 = true := vizMemCalc_run_72_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_79_1 : PLift (cut 72 79 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_79_1 : cut 72 79 9 8 = true := vizMemCalc_run_72_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_79_2 : PLift (rest 72 79 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_79_2 : rest 72 79 17 = true := vizMemCalc_run_72_79_2.down
theorem row_72_79 : Rows 72 79 80 := single (bind run_72_79_0 (bind run_72_79_1 run_72_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_55_0 : PLift (cut 73 55 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_55_0 : cut 73 55 0 14 = true := vizMemCalc_run_73_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_55_1 : PLift (cut 73 55 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_55_1 : cut 73 55 14 4 = true := vizMemCalc_run_73_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_55_2 : PLift (cut 73 55 18 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_55_2 : cut 73 55 18 1 = true := vizMemCalc_run_73_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_55_3 : PLift (cut 73 55 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_55_3 : cut 73 55 19 4 = true := vizMemCalc_run_73_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_55_4 : PLift (cut 73 55 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_55_4 : cut 73 55 23 15 = true := vizMemCalc_run_73_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_55_5 : PLift (rest 73 55 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_55_5 : rest 73 55 38 = true := vizMemCalc_run_73_55_5.down
theorem row_73_55 : Rows 73 55 56 := single (bind run_73_55_0 (bind run_73_55_1 (bind run_73_55_2 (bind run_73_55_3 (bind run_73_55_4 run_73_55_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_34_0 : PLift (cut 74 34 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_34_0 : cut 74 34 0 26 = true := vizMemCalc_run_74_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_34_1 : PLift (cut 74 34 26 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_34_1 : cut 74 34 26 15 = true := vizMemCalc_run_74_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_34_2 : PLift (rest 74 34 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_34_2 : rest 74 34 41 = true := vizMemCalc_run_74_34_2.down
theorem row_74_34 : Rows 74 34 35 := single (bind run_74_34_0 (bind run_74_34_1 run_74_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_55_0 : PLift (cut 74 55 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_55_0 : cut 74 55 0 7 = true := vizMemCalc_run_74_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_55_1 : PLift (cut 74 55 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_55_1 : cut 74 55 7 10 = true := vizMemCalc_run_74_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_55_2 : PLift (cut 74 55 17 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_55_2 : cut 74 55 17 12 = true := vizMemCalc_run_74_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_55_3 : PLift (cut 74 55 29 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_55_3 : cut 74 55 29 8 = true := vizMemCalc_run_74_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_55_4 : PLift (cut 74 55 37 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_55_4 : cut 74 55 37 1 = true := vizMemCalc_run_74_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_55_5 : PLift (cut 74 55 38 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_55_5 : cut 74 55 38 4 = true := vizMemCalc_run_74_55_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_55_6 : PLift (rest 74 55 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_55_6 : rest 74 55 42 = true := vizMemCalc_run_74_55_6.down
theorem row_74_55 : Rows 74 55 56 := single (bind run_74_55_0 (bind run_74_55_1 (bind run_74_55_2 (bind run_74_55_3 (bind run_74_55_4 (bind run_74_55_5 run_74_55_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_91_0 : PLift (cut 74 91 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_91_0 : cut 74 91 0 12 = true := vizMemCalc_run_74_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_91_1 : PLift (cut 74 91 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_91_1 : cut 74 91 12 10 = true := vizMemCalc_run_74_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_91_2 : PLift (cut 74 91 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_91_2 : cut 74 91 22 4 = true := vizMemCalc_run_74_91_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_91_3 : PLift (rest 74 91 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_91_3 : rest 74 91 26 = true := vizMemCalc_run_74_91_3.down
theorem row_74_91 : Rows 74 91 92 := single (bind run_74_91_0 (bind run_74_91_1 (bind run_74_91_2 run_74_91_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_51_0 : PLift (cut 75 51 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_51_0 : cut 75 51 0 10 = true := vizMemCalc_run_75_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_51_1 : PLift (cut 75 51 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_51_1 : cut 75 51 10 12 = true := vizMemCalc_run_75_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_51_2 : PLift (cut 75 51 22 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_51_2 : cut 75 51 22 7 = true := vizMemCalc_run_75_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_51_3 : PLift (rest 75 51 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_51_3 : rest 75 51 29 = true := vizMemCalc_run_75_51_3.down
theorem row_75_51 : Rows 75 51 52 := single (bind run_75_51_0 (bind run_75_51_1 (bind run_75_51_2 run_75_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_107_0 : PLift (rest 75 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_107_0 : rest 75 107 0 = true := vizMemCalc_run_75_107_0.down
theorem row_75_107 : Rows 75 107 108 := single run_75_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_10_0 : PLift (cut 80 10 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_10_0 : cut 80 10 0 1 = true := vizMemCalc_run_80_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_10_1 : PLift (cut 80 10 1 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_10_1 : cut 80 10 1 6 = true := vizMemCalc_run_80_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_10_2 : PLift (cut 80 10 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_10_2 : cut 80 10 7 3 = true := vizMemCalc_run_80_10_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_10_3 : PLift (cut 80 10 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_10_3 : cut 80 10 10 4 = true := vizMemCalc_run_80_10_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_10_4 : PLift (rest 80 10 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_10_4 : rest 80 10 14 = true := vizMemCalc_run_80_10_4.down
theorem row_80_10 : Rows 80 10 11 := single (bind run_80_10_0 (bind run_80_10_1 (bind run_80_10_2 (bind run_80_10_3 run_80_10_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_53_0 : PLift (rest 80 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_53_0 : rest 80 53 0 = true := vizMemCalc_run_80_53_0.down
theorem row_80_53 : Rows 80 53 54 := single run_80_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_18_0 : PLift (cut 84 18 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_18_0 : cut 84 18 0 6 = true := vizMemCalc_run_84_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_18_1 : PLift (cut 84 18 6 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_18_1 : cut 84 18 6 10 = true := vizMemCalc_run_84_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_18_2 : PLift (rest 84 18 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_18_2 : rest 84 18 16 = true := vizMemCalc_run_84_18_2.down
theorem row_84_18 : Rows 84 18 19 := single (bind run_84_18_0 (bind run_84_18_1 run_84_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_17_0 : PLift (cut 88 17 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_17_0 : cut 88 17 0 12 = true := vizMemCalc_run_88_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_17_1 : PLift (cut 88 17 12 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_17_1 : cut 88 17 12 1 = true := vizMemCalc_run_88_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_17_2 : PLift (cut 88 17 13 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_17_2 : cut 88 17 13 8 = true := vizMemCalc_run_88_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_17_3 : PLift (rest 88 17 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_17_3 : rest 88 17 21 = true := vizMemCalc_run_88_17_3.down
theorem row_88_17 : Rows 88 17 18 := single (bind run_88_17_0 (bind run_88_17_1 (bind run_88_17_2 run_88_17_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_37_0 : PLift (cut 88 37 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_37_0 : cut 88 37 0 9 = true := vizMemCalc_run_88_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_37_1 : PLift (cut 88 37 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_37_1 : cut 88 37 9 12 = true := vizMemCalc_run_88_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_37_2 : PLift (cut 88 37 21 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_37_2 : cut 88 37 21 15 = true := vizMemCalc_run_88_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_37_3 : PLift (rest 88 37 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_37_3 : rest 88 37 36 = true := vizMemCalc_run_88_37_3.down
theorem row_88_37 : Rows 88 37 38 := single (bind run_88_37_0 (bind run_88_37_1 (bind run_88_37_2 run_88_37_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_88_0 : PLift (cut 89 88 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_88_0 : cut 89 88 0 4 = true := vizMemCalc_run_89_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_88_1 : PLift (rest 89 88 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_88_1 : rest 89 88 4 = true := vizMemCalc_run_89_88_1.down
theorem row_89_88 : Rows 89 88 89 := single (bind run_89_88_0 run_89_88_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_40_0 : PLift (cut 97 40 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_40_0 : cut 97 40 0 23 = true := vizMemCalc_run_97_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_40_1 : PLift (rest 97 40 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_40_1 : rest 97 40 23 = true := vizMemCalc_run_97_40_1.down
theorem row_97_40 : Rows 97 40 41 := single (bind run_97_40_0 run_97_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_3_0 : PLift (cut 98 3 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_3_0 : cut 98 3 0 23 = true := vizMemCalc_run_98_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_3_1 : PLift (rest 98 3 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_3_1 : rest 98 3 23 = true := vizMemCalc_run_98_3_1.down
theorem row_98_3 : Rows 98 3 4 := single (bind run_98_3_0 run_98_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_40_0 : PLift (cut 98 40 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_40_0 : cut 98 40 0 20 = true := vizMemCalc_run_98_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_40_1 : PLift (cut 98 40 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_40_1 : cut 98 40 20 9 = true := vizMemCalc_run_98_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_40_2 : PLift (rest 98 40 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_40_2 : rest 98 40 29 = true := vizMemCalc_run_98_40_2.down
theorem row_98_40 : Rows 98 40 41 := single (bind run_98_40_0 (bind run_98_40_1 run_98_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_52_0 : PLift (rest 98 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_52_0 : rest 98 52 0 = true := vizMemCalc_run_98_52_0.down
theorem row_98_52 : Rows 98 52 53 := single run_98_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_68_0 : PLift (cut 98 68 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_68_0 : cut 98 68 0 5 = true := vizMemCalc_run_98_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_68_1 : PLift (cut 98 68 5 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_68_1 : cut 98 68 5 7 = true := vizMemCalc_run_98_68_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_68_2 : PLift (rest 98 68 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_68_2 : rest 98 68 12 = true := vizMemCalc_run_98_68_2.down
theorem row_98_68 : Rows 98 68 69 := single (bind run_98_68_0 (bind run_98_68_1 run_98_68_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_111_0 : PLift (cut 98 111 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_111_0 : cut 98 111 0 6 = true := vizMemCalc_run_98_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_111_1 : PLift (rest 98 111 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_111_1 : rest 98 111 6 = true := vizMemCalc_run_98_111_1.down
theorem row_98_111 : Rows 98 111 112 := single (bind run_98_111_0 run_98_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_60_0 : PLift (cut 101 60 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_60_0 : cut 101 60 0 14 = true := vizMemCalc_run_101_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_60_1 : PLift (cut 101 60 14 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_60_1 : cut 101 60 14 14 = true := vizMemCalc_run_101_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_60_2 : PLift (rest 101 60 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_60_2 : rest 101 60 28 = true := vizMemCalc_run_101_60_2.down
theorem row_101_60 : Rows 101 60 61 := single (bind run_101_60_0 (bind run_101_60_1 run_101_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_85_0 : PLift (cut 101 85 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_85_0 : cut 101 85 0 10 = true := vizMemCalc_run_101_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_85_1 : PLift (cut 101 85 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_85_1 : cut 101 85 10 7 = true := vizMemCalc_run_101_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_85_2 : PLift (rest 101 85 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_85_2 : rest 101 85 17 = true := vizMemCalc_run_101_85_2.down
theorem row_101_85 : Rows 101 85 86 := single (bind run_101_85_0 (bind run_101_85_1 run_101_85_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_1 : PLift (many 102 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_102_1 : many 102 1 2 = true := vizMemCalc_run_102_1.down
theorem row_102_1 : Rows 102 1 3 := block run_102_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_9_0 : PLift (cut 102 9 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_9_0 : cut 102 9 0 15 = true := vizMemCalc_run_102_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_9_1 : PLift (rest 102 9 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_9_1 : rest 102 9 15 = true := vizMemCalc_run_102_9_1.down
theorem row_102_9 : Rows 102 9 10 := single (bind run_102_9_0 run_102_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_69_0 : PLift (rest 102 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_69_0 : rest 102 69 0 = true := vizMemCalc_run_102_69_0.down
theorem row_102_69 : Rows 102 69 70 := single run_102_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_119_0 : PLift (cut 102 119 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_119_0 : cut 102 119 0 7 = true := vizMemCalc_run_102_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_119_1 : PLift (cut 102 119 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_119_1 : cut 102 119 7 4 = true := vizMemCalc_run_102_119_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_119_2 : PLift (rest 102 119 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_119_2 : rest 102 119 11 = true := vizMemCalc_run_102_119_2.down
theorem row_102_119 : Rows 102 119 120 := single (bind run_102_119_0 (bind run_102_119_1 run_102_119_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_2_0 : PLift (rest 104 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_2_0 : rest 104 2 0 = true := vizMemCalc_run_104_2_0.down
theorem row_104_2 : Rows 104 2 3 := single run_104_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_4_0 : PLift (cut 109 4 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_4_0 : cut 109 4 0 6 = true := vizMemCalc_run_109_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_4_1 : PLift (rest 109 4 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_4_1 : rest 109 4 6 = true := vizMemCalc_run_109_4_1.down
theorem row_109_4 : Rows 109 4 5 := single (bind run_109_4_0 run_109_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_7_0 : PLift (cut 113 7 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_113_7_0 : cut 113 7 0 6 = true := vizMemCalc_run_113_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_7_1 : PLift (rest 113 7 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_7_1 : rest 113 7 6 = true := vizMemCalc_run_113_7_1.down
theorem row_113_7 : Rows 113 7 8 := single (bind run_113_7_0 run_113_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_0 : PLift (many 118 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_118_0 : many 118 0 2 = true := vizMemCalc_run_118_0.down
theorem row_118_0 : Rows 118 0 2 := block run_118_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_25_0 : PLift (cut 118 25 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_25_0 : cut 118 25 0 14 = true := vizMemCalc_run_118_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_25_1 : PLift (cut 118 25 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_25_1 : cut 118 25 14 11 = true := vizMemCalc_run_118_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_25_2 : PLift (cut 118 25 25 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_25_2 : cut 118 25 25 13 = true := vizMemCalc_run_118_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_25_3 : PLift (rest 118 25 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_25_3 : rest 118 25 38 = true := vizMemCalc_run_118_25_3.down
theorem row_118_25 : Rows 118 25 26 := single (bind run_118_25_0 (bind run_118_25_1 (bind run_118_25_2 run_118_25_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_94_0 : PLift (rest 118 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_94_0 : rest 118 94 0 = true := vizMemCalc_run_118_94_0.down
theorem row_118_94 : Rows 118 94 95 := single run_118_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_108_0 : PLift (cut 118 108 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_108_0 : cut 118 108 0 9 = true := vizMemCalc_run_118_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_108_1 : PLift (rest 118 108 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_108_1 : rest 118 108 9 = true := vizMemCalc_run_118_108_1.down
theorem row_118_108 : Rows 118 108 109 := single (bind run_118_108_0 run_118_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_109_0 : PLift (cut 118 109 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_109_0 : cut 118 109 0 7 = true := vizMemCalc_run_118_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_109_1 : PLift (rest 118 109 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_109_1 : rest 118 109 7 = true := vizMemCalc_run_118_109_1.down
theorem row_118_109 : Rows 118 109 110 := single (bind run_118_109_0 run_118_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_116 : PLift (many 118 116 30 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_118_116 : many 118 116 30 = true := vizMemCalc_run_118_116.down
theorem row_118_116 : Rows 118 116 146 := block run_118_116

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_12_0 : PLift (rest 119 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_12_0 : rest 119 12 0 = true := vizMemCalc_run_119_12_0.down
theorem row_119_12 : Rows 119 12 13 := single run_119_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_23_0 : PLift (cut 119 23 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_23_0 : cut 119 23 0 19 = true := vizMemCalc_run_119_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_23_1 : PLift (cut 119 23 19 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_23_1 : cut 119 23 19 14 = true := vizMemCalc_run_119_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_23_2 : PLift (cut 119 23 33 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_23_2 : cut 119 23 33 8 = true := vizMemCalc_run_119_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_23_3 : PLift (rest 119 23 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_23_3 : rest 119 23 41 = true := vizMemCalc_run_119_23_3.down
theorem row_119_23 : Rows 119 23 24 := single (bind run_119_23_0 (bind run_119_23_1 (bind run_119_23_2 run_119_23_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_100_0 : PLift (rest 119 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_100_0 : rest 119 100 0 = true := vizMemCalc_run_119_100_0.down
theorem row_119_100 : Rows 119 100 101 := single run_119_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_106_0 : PLift (rest 119 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_106_0 : rest 119 106 0 = true := vizMemCalc_run_119_106_0.down
theorem row_119_106 : Rows 119 106 107 := single run_119_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_35_0 : PLift (cut 122 35 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_35_0 : cut 122 35 0 9 = true := vizMemCalc_run_122_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_35_1 : PLift (cut 122 35 9 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_35_1 : cut 122 35 9 14 = true := vizMemCalc_run_122_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_35_2 : PLift (rest 122 35 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_35_2 : rest 122 35 23 = true := vizMemCalc_run_122_35_2.down
theorem row_122_35 : Rows 122 35 36 := single (bind run_122_35_0 (bind run_122_35_1 run_122_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_32_0 : PLift (cut 123 32 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_32_0 : cut 123 32 0 7 = true := vizMemCalc_run_123_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_32_1 : PLift (rest 123 32 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_32_1 : rest 123 32 7 = true := vizMemCalc_run_123_32_1.down
theorem row_123_32 : Rows 123 32 33 := single (bind run_123_32_0 run_123_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_13_0 : PLift (cut 125 13 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_13_0 : cut 125 13 0 18 = true := vizMemCalc_run_125_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_13_1 : PLift (rest 125 13 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_13_1 : rest 125 13 18 = true := vizMemCalc_run_125_13_1.down
theorem row_125_13 : Rows 125 13 14 := single (bind run_125_13_0 run_125_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_14_0 : PLift (cut 125 14 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_14_0 : cut 125 14 0 24 = true := vizMemCalc_run_125_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_14_1 : PLift (rest 125 14 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_14_1 : rest 125 14 24 = true := vizMemCalc_run_125_14_1.down
theorem row_125_14 : Rows 125 14 15 := single (bind run_125_14_0 run_125_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_12_0 : PLift (rest 126 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_12_0 : rest 126 12 0 = true := vizMemCalc_run_126_12_0.down
theorem row_126_12 : Rows 126 12 13 := single run_126_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_48_0 : PLift (rest 127 48 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_48_0 : rest 127 48 0 = true := vizMemCalc_run_127_48_0.down
theorem row_127_48 : Rows 127 48 49 := single run_127_48_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_74_0 : PLift (rest 127 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_74_0 : rest 127 74 0 = true := vizMemCalc_run_127_74_0.down
theorem row_127_74 : Rows 127 74 75 := single run_127_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_5_0 : PLift (cut 129 5 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_5_0 : cut 129 5 0 8 = true := vizMemCalc_run_129_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_5_1 : PLift (cut 129 5 8 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_5_1 : cut 129 5 8 21 = true := vizMemCalc_run_129_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_5_2 : PLift (rest 129 5 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_5_2 : rest 129 5 29 = true := vizMemCalc_run_129_5_2.down
theorem row_129_5 : Rows 129 5 6 := single (bind run_129_5_0 (bind run_129_5_1 run_129_5_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_6_0 : PLift (rest 129 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_6_0 : rest 129 6 0 = true := vizMemCalc_run_129_6_0.down
theorem row_129_6 : Rows 129 6 7 := single run_129_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_27_0 : PLift (cut 129 27 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_27_0 : cut 129 27 0 28 = true := vizMemCalc_run_129_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_27_1 : PLift (rest 129 27 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_27_1 : rest 129 27 28 = true := vizMemCalc_run_129_27_1.down
theorem row_129_27 : Rows 129 27 28 := single (bind run_129_27_0 run_129_27_1)


end KTen.SupportBatch
