import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_12_0 : PLift (many 12 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_12_0 : many 12 0 2 = true := vizMemCalc_run_12_0.down
theorem row_12_0 : Rows 12 0 2 := block run_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_5 : PLift (many 25 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_5 : many 25 5 2 = true := vizMemCalc_run_25_5.down
theorem row_25_5 : Rows 25 5 7 := block run_25_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_28_0 : PLift (rest 26 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_28_0 : rest 26 28 0 = true := vizMemCalc_run_26_28_0.down
theorem row_26_28 : Rows 26 28 29 := single run_26_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_18_0 : PLift (cut 27 18 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_18_0 : cut 27 18 0 17 = true := vizMemCalc_run_27_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_18_1 : PLift (cut 27 18 17 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_18_1 : cut 27 18 17 12 = true := vizMemCalc_run_27_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_18_2 : PLift (rest 27 18 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_18_2 : rest 27 18 29 = true := vizMemCalc_run_27_18_2.down
theorem row_27_18 : Rows 27 18 19 := single (bind run_27_18_0 (bind run_27_18_1 run_27_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_12 : PLift (many 28 12 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_12 : many 28 12 3 = true := vizMemCalc_run_28_12.down
theorem row_28_12 : Rows 28 12 15 := block run_28_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_56 : PLift (many 28 56 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_56 : many 28 56 4 = true := vizMemCalc_run_28_56.down
theorem row_28_56 : Rows 28 56 60 := block run_28_56

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_11_0 : PLift (rest 38 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_11_0 : rest 38 11 0 = true := vizMemCalc_run_38_11_0.down
theorem row_38_11 : Rows 38 11 12 := single run_38_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_7_0 : PLift (rest 44 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_44_7_0 : rest 44 7 0 = true := vizMemCalc_run_44_7_0.down
theorem row_44_7 : Rows 44 7 8 := single run_44_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_37_0 : PLift (rest 45 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_37_0 : rest 45 37 0 = true := vizMemCalc_run_45_37_0.down
theorem row_45_37 : Rows 45 37 38 := single run_45_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_79_0 : PLift (cut 45 79 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_79_0 : cut 45 79 0 7 = true := vizMemCalc_run_45_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_79_1 : PLift (cut 45 79 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_79_1 : cut 45 79 7 5 = true := vizMemCalc_run_45_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_79_2 : PLift (cut 45 79 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_79_2 : cut 45 79 12 6 = true := vizMemCalc_run_45_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_79_3 : PLift (rest 45 79 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_79_3 : rest 45 79 18 = true := vizMemCalc_run_45_79_3.down
theorem row_45_79 : Rows 45 79 80 := single (bind run_45_79_0 (bind run_45_79_1 (bind run_45_79_2 run_45_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_33_0 : PLift (rest 46 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_33_0 : rest 46 33 0 = true := vizMemCalc_run_46_33_0.down
theorem row_46_33 : Rows 46 33 34 := single run_46_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_14_0 : PLift (rest 47 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_14_0 : rest 47 14 0 = true := vizMemCalc_run_47_14_0.down
theorem row_47_14 : Rows 47 14 15 := single run_47_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_56_0 : PLift (cut 47 56 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_56_0 : cut 47 56 0 19 = true := vizMemCalc_run_47_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_56_1 : PLift (cut 47 56 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_56_1 : cut 47 56 19 8 = true := vizMemCalc_run_47_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_56_2 : PLift (rest 47 56 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_56_2 : rest 47 56 27 = true := vizMemCalc_run_47_56_2.down
theorem row_47_56 : Rows 47 56 57 := single (bind run_47_56_0 (bind run_47_56_1 run_47_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_65 : PLift (many 47 65 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_65 : many 47 65 2 = true := vizMemCalc_run_47_65.down
theorem row_47_65 : Rows 47 65 67 := block run_47_65

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_44_0 : PLift (cut 49 44 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_44_0 : cut 49 44 0 11 = true := vizMemCalc_run_49_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_44_1 : PLift (cut 49 44 11 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_44_1 : cut 49 44 11 14 = true := vizMemCalc_run_49_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_44_2 : PLift (cut 49 44 25 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_44_2 : cut 49 44 25 13 = true := vizMemCalc_run_49_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_44_3 : PLift (rest 49 44 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_44_3 : rest 49 44 38 = true := vizMemCalc_run_49_44_3.down
theorem row_49_44 : Rows 49 44 45 := single (bind run_49_44_0 (bind run_49_44_1 (bind run_49_44_2 run_49_44_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_5 : PLift (many 50 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_50_5 : many 50 5 2 = true := vizMemCalc_run_50_5.down
theorem row_50_5 : Rows 50 5 7 := block run_50_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_23_0 : PLift (cut 50 23 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_23_0 : cut 50 23 0 11 = true := vizMemCalc_run_50_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_23_1 : PLift (cut 50 23 11 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_23_1 : cut 50 23 11 24 = true := vizMemCalc_run_50_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_23_2 : PLift (rest 50 23 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_23_2 : rest 50 23 35 = true := vizMemCalc_run_50_23_2.down
theorem row_50_23 : Rows 50 23 24 := single (bind run_50_23_0 (bind run_50_23_1 run_50_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_49_0 : PLift (cut 51 49 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_49_0 : cut 51 49 0 22 = true := vizMemCalc_run_51_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_49_1 : PLift (rest 51 49 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_49_1 : rest 51 49 22 = true := vizMemCalc_run_51_49_1.down
theorem row_51_49 : Rows 51 49 50 := single (bind run_51_49_0 run_51_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_27_0 : PLift (cut 52 27 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_27_0 : cut 52 27 0 16 = true := vizMemCalc_run_52_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_27_1 : PLift (cut 52 27 16 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_27_1 : cut 52 27 16 9 = true := vizMemCalc_run_52_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_27_2 : PLift (cut 52 27 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_27_2 : cut 52 27 25 4 = true := vizMemCalc_run_52_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_27_3 : PLift (cut 52 27 29 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_27_3 : cut 52 27 29 11 = true := vizMemCalc_run_52_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_27_4 : PLift (rest 52 27 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_27_4 : rest 52 27 40 = true := vizMemCalc_run_52_27_4.down
theorem row_52_27 : Rows 52 27 28 := single (bind run_52_27_0 (bind run_52_27_1 (bind run_52_27_2 (bind run_52_27_3 run_52_27_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_61_0 : PLift (cut 52 61 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_61_0 : cut 52 61 0 18 = true := vizMemCalc_run_52_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_61_1 : PLift (cut 52 61 18 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_61_1 : cut 52 61 18 14 = true := vizMemCalc_run_52_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_61_2 : PLift (cut 52 61 32 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_61_2 : cut 52 61 32 13 = true := vizMemCalc_run_52_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_61_3 : PLift (rest 52 61 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_61_3 : rest 52 61 45 = true := vizMemCalc_run_52_61_3.down
theorem row_52_61 : Rows 52 61 62 := single (bind run_52_61_0 (bind run_52_61_1 (bind run_52_61_2 run_52_61_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_123_0 : PLift (rest 52 123 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_123_0 : rest 52 123 0 = true := vizMemCalc_run_52_123_0.down
theorem row_52_123 : Rows 52 123 124 := single run_52_123_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_28_0 : PLift (rest 54 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_28_0 : rest 54 28 0 = true := vizMemCalc_run_54_28_0.down
theorem row_54_28 : Rows 54 28 29 := single run_54_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_39_0 : PLift (cut 54 39 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_39_0 : cut 54 39 0 12 = true := vizMemCalc_run_54_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_39_1 : PLift (cut 54 39 12 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_39_1 : cut 54 39 12 14 = true := vizMemCalc_run_54_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_39_2 : PLift (rest 54 39 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_39_2 : rest 54 39 26 = true := vizMemCalc_run_54_39_2.down
theorem row_54_39 : Rows 54 39 40 := single (bind run_54_39_0 (bind run_54_39_1 run_54_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_101_0 : PLift (cut 58 101 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_101_0 : cut 58 101 0 9 = true := vizMemCalc_run_58_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_101_1 : PLift (rest 58 101 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_101_1 : rest 58 101 9 = true := vizMemCalc_run_58_101_1.down
theorem row_58_101 : Rows 58 101 102 := single (bind run_58_101_0 run_58_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_2_0 : PLift (cut 59 2 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_2_0 : cut 59 2 0 27 = true := vizMemCalc_run_59_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_2_1 : PLift (cut 59 2 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_2_1 : cut 59 2 27 4 = true := vizMemCalc_run_59_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_2_2 : PLift (rest 59 2 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_2_2 : rest 59 2 31 = true := vizMemCalc_run_59_2_2.down
theorem row_59_2 : Rows 59 2 3 := single (bind run_59_2_0 (bind run_59_2_1 run_59_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_67_0 : PLift (cut 59 67 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_67_0 : cut 59 67 0 11 = true := vizMemCalc_run_59_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_67_1 : PLift (rest 59 67 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_67_1 : rest 59 67 11 = true := vizMemCalc_run_59_67_1.down
theorem row_59_67 : Rows 59 67 68 := single (bind run_59_67_0 run_59_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_84_0 : PLift (rest 59 84 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_84_0 : rest 59 84 0 = true := vizMemCalc_run_59_84_0.down
theorem row_59_84 : Rows 59 84 85 := single run_59_84_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_0_0 : PLift (rest 63 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_0_0 : rest 63 0 0 = true := vizMemCalc_run_63_0_0.down
theorem row_63_0 : Rows 63 0 1 := single run_63_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_6 : PLift (many 63 6 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_6 : many 63 6 2 = true := vizMemCalc_run_63_6.down
theorem row_63_6 : Rows 63 6 8 := block run_63_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_48_0 : PLift (rest 63 48 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_48_0 : rest 63 48 0 = true := vizMemCalc_run_63_48_0.down
theorem row_63_48 : Rows 63 48 49 := single run_63_48_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_64_21 : PLift (many 64 21 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_64_21 : many 64 21 2 = true := vizMemCalc_run_64_21.down
theorem row_64_21 : Rows 64 21 23 := block run_64_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_45_0 : PLift (rest 67 45 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_45_0 : rest 67 45 0 = true := vizMemCalc_run_67_45_0.down
theorem row_67_45 : Rows 67 45 46 := single run_67_45_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_53_0 : PLift (cut 68 53 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_68_53_0 : cut 68 53 0 4 = true := vizMemCalc_run_68_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_53_1 : PLift (rest 68 53 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_53_1 : rest 68 53 4 = true := vizMemCalc_run_68_53_1.down
theorem row_68_53 : Rows 68 53 54 := single (bind run_68_53_0 run_68_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_51_0 : PLift (cut 69 51 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_51_0 : cut 69 51 0 13 = true := vizMemCalc_run_69_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_51_1 : PLift (cut 69 51 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_51_1 : cut 69 51 13 14 = true := vizMemCalc_run_69_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_51_2 : PLift (rest 69 51 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_51_2 : rest 69 51 27 = true := vizMemCalc_run_69_51_2.down
theorem row_69_51 : Rows 69 51 52 := single (bind run_69_51_0 (bind run_69_51_1 run_69_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_33_0 : PLift (cut 71 33 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_33_0 : cut 71 33 0 11 = true := vizMemCalc_run_71_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_33_1 : PLift (cut 71 33 11 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_33_1 : cut 71 33 11 10 = true := vizMemCalc_run_71_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_33_2 : PLift (rest 71 33 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_33_2 : rest 71 33 21 = true := vizMemCalc_run_71_33_2.down
theorem row_71_33 : Rows 71 33 34 := single (bind run_71_33_0 (bind run_71_33_1 run_71_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_19_0 : PLift (cut 72 19 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_19_0 : cut 72 19 0 27 = true := vizMemCalc_run_72_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_19_1 : PLift (rest 72 19 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_19_1 : rest 72 19 27 = true := vizMemCalc_run_72_19_1.down
theorem row_72_19 : Rows 72 19 20 := single (bind run_72_19_0 run_72_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_72_0 : PLift (cut 72 72 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_72_0 : cut 72 72 0 14 = true := vizMemCalc_run_72_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_72_1 : PLift (rest 72 72 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_72_1 : rest 72 72 14 = true := vizMemCalc_run_72_72_1.down
theorem row_72_72 : Rows 72 72 73 := single (bind run_72_72_0 run_72_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_10 : PLift (many 73 10 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_10 : many 73 10 3 = true := vizMemCalc_run_73_10.down
theorem row_73_10 : Rows 73 10 13 := block run_73_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_23_0 : PLift (cut 73 23 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_23_0 : cut 73 23 0 29 = true := vizMemCalc_run_73_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_23_1 : PLift (rest 73 23 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_23_1 : rest 73 23 29 = true := vizMemCalc_run_73_23_1.down
theorem row_73_23 : Rows 73 23 24 := single (bind run_73_23_0 run_73_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_38_0 : PLift (cut 73 38 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_38_0 : cut 73 38 0 34 = true := vizMemCalc_run_73_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_38_1 : PLift (rest 73 38 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_38_1 : rest 73 38 34 = true := vizMemCalc_run_73_38_1.down
theorem row_73_38 : Rows 73 38 39 := single (bind run_73_38_0 run_73_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_61_0 : PLift (cut 74 61 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_61_0 : cut 74 61 0 24 = true := vizMemCalc_run_74_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_61_1 : PLift (cut 74 61 24 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_61_1 : cut 74 61 24 14 = true := vizMemCalc_run_74_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_61_2 : PLift (cut 74 61 38 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_61_2 : cut 74 61 38 3 = true := vizMemCalc_run_74_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_61_3 : PLift (rest 74 61 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_61_3 : rest 74 61 41 = true := vizMemCalc_run_74_61_3.down
theorem row_74_61 : Rows 74 61 62 := single (bind run_74_61_0 (bind run_74_61_1 (bind run_74_61_2 run_74_61_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_88_0 : PLift (cut 74 88 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_88_0 : cut 74 88 0 11 = true := vizMemCalc_run_74_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_88_1 : PLift (cut 74 88 11 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_88_1 : cut 74 88 11 14 = true := vizMemCalc_run_74_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_88_2 : PLift (rest 74 88 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_88_2 : rest 74 88 25 = true := vizMemCalc_run_74_88_2.down
theorem row_74_88 : Rows 74 88 89 := single (bind run_74_88_0 (bind run_74_88_1 run_74_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_95_0 : PLift (cut 74 95 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_95_0 : cut 74 95 0 5 = true := vizMemCalc_run_74_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_95_1 : PLift (cut 74 95 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_95_1 : cut 74 95 5 4 = true := vizMemCalc_run_74_95_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_95_2 : PLift (cut 74 95 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_95_2 : cut 74 95 9 5 = true := vizMemCalc_run_74_95_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_95_3 : PLift (cut 74 95 14 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_95_3 : cut 74 95 14 3 = true := vizMemCalc_run_74_95_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_95_4 : PLift (cut 74 95 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_95_4 : cut 74 95 17 6 = true := vizMemCalc_run_74_95_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_95_5 : PLift (rest 74 95 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_95_5 : rest 74 95 23 = true := vizMemCalc_run_74_95_5.down
theorem row_74_95 : Rows 74 95 96 := single (bind run_74_95_0 (bind run_74_95_1 (bind run_74_95_2 (bind run_74_95_3 (bind run_74_95_4 run_74_95_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_13_0 : PLift (cut 77 13 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_13_0 : cut 77 13 0 3 = true := vizMemCalc_run_77_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_13_1 : PLift (rest 77 13 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_13_1 : rest 77 13 3 = true := vizMemCalc_run_77_13_1.down
theorem row_77_13 : Rows 77 13 14 := single (bind run_77_13_0 run_77_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_28_0 : PLift (cut 80 28 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_28_0 : cut 80 28 0 27 = true := vizMemCalc_run_80_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_28_1 : PLift (rest 80 28 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_28_1 : rest 80 28 27 = true := vizMemCalc_run_80_28_1.down
theorem row_80_28 : Rows 80 28 29 := single (bind run_80_28_0 run_80_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_83_0 : PLift (cut 82 83 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_83_0 : cut 82 83 0 13 = true := vizMemCalc_run_82_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_83_1 : PLift (cut 82 83 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_83_1 : cut 82 83 13 10 = true := vizMemCalc_run_82_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_83_2 : PLift (rest 82 83 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_83_2 : rest 82 83 23 = true := vizMemCalc_run_82_83_2.down
theorem row_82_83 : Rows 82 83 84 := single (bind run_82_83_0 (bind run_82_83_1 run_82_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_84_0 : PLift (cut 82 84 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_84_0 : cut 82 84 0 12 = true := vizMemCalc_run_82_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_84_1 : PLift (cut 82 84 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_84_1 : cut 82 84 12 11 = true := vizMemCalc_run_82_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_84_2 : PLift (rest 82 84 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_84_2 : rest 82 84 23 = true := vizMemCalc_run_82_84_2.down
theorem row_82_84 : Rows 82 84 85 := single (bind run_82_84_0 (bind run_82_84_1 run_82_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_105 : PLift (many 82 105 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_82_105 : many 82 105 2 = true := vizMemCalc_run_82_105.down
theorem row_82_105 : Rows 82 105 107 := block run_82_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_86_0 : PLift (cut 87 86 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_86_0 : cut 87 86 0 5 = true := vizMemCalc_run_87_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_86_1 : PLift (rest 87 86 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_86_1 : rest 87 86 5 = true := vizMemCalc_run_87_86_1.down
theorem row_87_86 : Rows 87 86 87 := single (bind run_87_86_0 run_87_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_77_0 : PLift (rest 88 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_77_0 : rest 88 77 0 = true := vizMemCalc_run_88_77_0.down
theorem row_88_77 : Rows 88 77 78 := single run_88_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_94_0 : PLift (rest 88 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_94_0 : rest 88 94 0 = true := vizMemCalc_run_88_94_0.down
theorem row_88_94 : Rows 88 94 95 := single run_88_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_102_0 : PLift (cut 88 102 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_102_0 : cut 88 102 0 7 = true := vizMemCalc_run_88_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_102_1 : PLift (rest 88 102 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_102_1 : rest 88 102 7 = true := vizMemCalc_run_88_102_1.down
theorem row_88_102 : Rows 88 102 103 := single (bind run_88_102_0 run_88_102_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_71_0 : PLift (rest 89 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_71_0 : rest 89 71 0 = true := vizMemCalc_run_89_71_0.down
theorem row_89_71 : Rows 89 71 72 := single run_89_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_92_0 : PLift (cut 89 92 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_92_0 : cut 89 92 0 6 = true := vizMemCalc_run_89_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_92_1 : PLift (rest 89 92 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_92_1 : rest 89 92 6 = true := vizMemCalc_run_89_92_1.down
theorem row_89_92 : Rows 89 92 93 := single (bind run_89_92_0 run_89_92_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_96_0 : PLift (many 96 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_96_0 : many 96 0 3 = true := vizMemCalc_run_96_0.down
theorem row_96_0 : Rows 96 0 3 := block run_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_21_0 : PLift (cut 97 21 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_21_0 : cut 97 21 0 17 = true := vizMemCalc_run_97_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_21_1 : PLift (rest 97 21 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_21_1 : rest 97 21 17 = true := vizMemCalc_run_97_21_1.down
theorem row_97_21 : Rows 97 21 22 := single (bind run_97_21_0 run_97_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_42_0 : PLift (cut 100 42 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_42_0 : cut 100 42 0 3 = true := vizMemCalc_run_100_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_42_1 : PLift (rest 100 42 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_42_1 : rest 100 42 3 = true := vizMemCalc_run_100_42_1.down
theorem row_100_42 : Rows 100 42 43 := single (bind run_100_42_0 run_100_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_28_0 : PLift (cut 101 28 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_28_0 : cut 101 28 0 18 = true := vizMemCalc_run_101_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_28_1 : PLift (rest 101 28 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_28_1 : rest 101 28 18 = true := vizMemCalc_run_101_28_1.down
theorem row_101_28 : Rows 101 28 29 := single (bind run_101_28_0 run_101_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_100_0 : PLift (cut 103 100 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_100_0 : cut 103 100 0 8 = true := vizMemCalc_run_103_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_100_1 : PLift (rest 103 100 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_100_1 : rest 103 100 8 = true := vizMemCalc_run_103_100_1.down
theorem row_103_100 : Rows 103 100 101 := single (bind run_103_100_0 run_103_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_17_0 : PLift (cut 105 17 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_17_0 : cut 105 17 0 10 = true := vizMemCalc_run_105_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_17_1 : PLift (cut 105 17 10 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_17_1 : cut 105 17 10 1 = true := vizMemCalc_run_105_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_17_2 : PLift (cut 105 17 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_17_2 : cut 105 17 11 9 = true := vizMemCalc_run_105_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_17_3 : PLift (cut 105 17 20 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_17_3 : cut 105 17 20 8 = true := vizMemCalc_run_105_17_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_17_4 : PLift (rest 105 17 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_17_4 : rest 105 17 28 = true := vizMemCalc_run_105_17_4.down
theorem row_105_17 : Rows 105 17 18 := single (bind run_105_17_0 (bind run_105_17_1 (bind run_105_17_2 (bind run_105_17_3 run_105_17_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_35_0 : PLift (cut 105 35 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_35_0 : cut 105 35 0 27 = true := vizMemCalc_run_105_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_35_1 : PLift (rest 105 35 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_35_1 : rest 105 35 27 = true := vizMemCalc_run_105_35_1.down
theorem row_105_35 : Rows 105 35 36 := single (bind run_105_35_0 run_105_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_80_0 : PLift (cut 105 80 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_80_0 : cut 105 80 0 1 = true := vizMemCalc_run_105_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_80_1 : PLift (cut 105 80 1 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_80_1 : cut 105 80 1 1 = true := vizMemCalc_run_105_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_80_2 : PLift (cut 105 80 2 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_80_2 : cut 105 80 2 7 = true := vizMemCalc_run_105_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_80_3 : PLift (cut 105 80 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_80_3 : cut 105 80 9 3 = true := vizMemCalc_run_105_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_80_4 : PLift (cut 105 80 12 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_80_4 : cut 105 80 12 1 = true := vizMemCalc_run_105_80_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_80_5 : PLift (cut 105 80 13 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_80_5 : cut 105 80 13 8 = true := vizMemCalc_run_105_80_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_80_6 : PLift (rest 105 80 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_80_6 : rest 105 80 21 = true := vizMemCalc_run_105_80_6.down
theorem row_105_80 : Rows 105 80 81 := single (bind run_105_80_0 (bind run_105_80_1 (bind run_105_80_2 (bind run_105_80_3 (bind run_105_80_4 (bind run_105_80_5 run_105_80_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_46_0 : PLift (rest 109 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_46_0 : rest 109 46 0 = true := vizMemCalc_run_109_46_0.down
theorem row_109_46 : Rows 109 46 47 := single run_109_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_74_0 : PLift (cut 109 74 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_74_0 : cut 109 74 0 1 = true := vizMemCalc_run_109_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_74_1 : PLift (rest 109 74 1 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_74_1 : rest 109 74 1 = true := vizMemCalc_run_109_74_1.down
theorem row_109_74 : Rows 109 74 75 := single (bind run_109_74_0 run_109_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_2 : PLift (many 118 2 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_118_2 : many 118 2 2 = true := vizMemCalc_run_118_2.down
theorem row_118_2 : Rows 118 2 4 := block run_118_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_51_0 : PLift (cut 118 51 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_51_0 : cut 118 51 0 9 = true := vizMemCalc_run_118_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_51_1 : PLift (cut 118 51 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_51_1 : cut 118 51 9 4 = true := vizMemCalc_run_118_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_51_2 : PLift (cut 118 51 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_51_2 : cut 118 51 13 7 = true := vizMemCalc_run_118_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_51_3 : PLift (cut 118 51 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_51_3 : cut 118 51 20 6 = true := vizMemCalc_run_118_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_51_4 : PLift (rest 118 51 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_51_4 : rest 118 51 26 = true := vizMemCalc_run_118_51_4.down
theorem row_118_51 : Rows 118 51 52 := single (bind run_118_51_0 (bind run_118_51_1 (bind run_118_51_2 (bind run_118_51_3 run_118_51_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_72_0 : PLift (cut 118 72 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_72_0 : cut 118 72 0 10 = true := vizMemCalc_run_118_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_72_1 : PLift (cut 118 72 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_72_1 : cut 118 72 10 9 = true := vizMemCalc_run_118_72_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_72_2 : PLift (rest 118 72 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_72_2 : rest 118 72 19 = true := vizMemCalc_run_118_72_2.down
theorem row_118_72 : Rows 118 72 73 := single (bind run_118_72_0 (bind run_118_72_1 run_118_72_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_25_0 : PLift (cut 119 25 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_25_0 : cut 119 25 0 20 = true := vizMemCalc_run_119_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_25_1 : PLift (cut 119 25 20 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_25_1 : cut 119 25 20 21 = true := vizMemCalc_run_119_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_25_2 : PLift (rest 119 25 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_25_2 : rest 119 25 41 = true := vizMemCalc_run_119_25_2.down
theorem row_119_25 : Rows 119 25 26 := single (bind run_119_25_0 (bind run_119_25_1 run_119_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_94_0 : PLift (cut 119 94 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_94_0 : cut 119 94 0 6 = true := vizMemCalc_run_119_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_94_1 : PLift (cut 119 94 6 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_94_1 : cut 119 94 6 18 = true := vizMemCalc_run_119_94_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_94_2 : PLift (rest 119 94 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_94_2 : rest 119 94 24 = true := vizMemCalc_run_119_94_2.down
theorem row_119_94 : Rows 119 94 95 := single (bind run_119_94_0 (bind run_119_94_1 run_119_94_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_97_0 : PLift (cut 119 97 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_97_0 : cut 119 97 0 5 = true := vizMemCalc_run_119_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_97_1 : PLift (cut 119 97 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_97_1 : cut 119 97 5 3 = true := vizMemCalc_run_119_97_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_97_2 : PLift (cut 119 97 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_97_2 : cut 119 97 8 1 = true := vizMemCalc_run_119_97_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_97_3 : PLift (cut 119 97 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_97_3 : cut 119 97 9 8 = true := vizMemCalc_run_119_97_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_97_4 : PLift (cut 119 97 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_97_4 : cut 119 97 17 1 = true := vizMemCalc_run_119_97_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_97_5 : PLift (cut 119 97 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_97_5 : cut 119 97 18 3 = true := vizMemCalc_run_119_97_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_97_6 : PLift (rest 119 97 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_97_6 : rest 119 97 21 = true := vizMemCalc_run_119_97_6.down
theorem row_119_97 : Rows 119 97 98 := single (bind run_119_97_0 (bind run_119_97_1 (bind run_119_97_2 (bind run_119_97_3 (bind run_119_97_4 (bind run_119_97_5 run_119_97_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_21_0 : PLift (rest 121 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_21_0 : rest 121 21 0 = true := vizMemCalc_run_121_21_0.down
theorem row_121_21 : Rows 121 21 22 := single run_121_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_31_0 : PLift (cut 123 31 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_31_0 : cut 123 31 0 5 = true := vizMemCalc_run_123_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_31_1 : PLift (rest 123 31 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_31_1 : rest 123 31 5 = true := vizMemCalc_run_123_31_1.down
theorem row_123_31 : Rows 123 31 32 := single (bind run_123_31_0 run_123_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_34_0 : PLift (cut 127 34 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_34_0 : cut 127 34 0 8 = true := vizMemCalc_run_127_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_34_1 : PLift (cut 127 34 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_34_1 : cut 127 34 8 3 = true := vizMemCalc_run_127_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_34_2 : PLift (cut 127 34 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_34_2 : cut 127 34 11 8 = true := vizMemCalc_run_127_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_34_3 : PLift (rest 127 34 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_34_3 : rest 127 34 19 = true := vizMemCalc_run_127_34_3.down
theorem row_127_34 : Rows 127 34 35 := single (bind run_127_34_0 (bind run_127_34_1 (bind run_127_34_2 run_127_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_82_0 : PLift (rest 127 82 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_82_0 : rest 127 82 0 = true := vizMemCalc_run_127_82_0.down
theorem row_127_82 : Rows 127 82 83 := single run_127_82_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_12 : PLift (many 128 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_12 : many 128 12 2 = true := vizMemCalc_run_128_12.down
theorem row_128_12 : Rows 128 12 14 := block run_128_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_36_0 : PLift (rest 128 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_36_0 : rest 128 36 0 = true := vizMemCalc_run_128_36_0.down
theorem row_128_36 : Rows 128 36 37 := single run_128_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_39_0 : PLift (cut 128 39 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_39_0 : cut 128 39 0 15 = true := vizMemCalc_run_128_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_39_1 : PLift (rest 128 39 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_39_1 : rest 128 39 15 = true := vizMemCalc_run_128_39_1.down
theorem row_128_39 : Rows 128 39 40 := single (bind run_128_39_0 run_128_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_119_0 : PLift (cut 129 119 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_119_0 : cut 129 119 0 4 = true := vizMemCalc_run_129_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_119_1 : PLift (rest 129 119 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_119_1 : rest 129 119 4 = true := vizMemCalc_run_129_119_1.down
theorem row_129_119 : Rows 129 119 120 := single (bind run_129_119_0 run_129_119_1)


end KTen.SupportBatch
