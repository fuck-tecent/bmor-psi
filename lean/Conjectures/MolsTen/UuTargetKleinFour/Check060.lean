import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_0_0 : PLift (cut 6 0 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_0_0 : cut 6 0 0 4 = true := vizMemCalc_run_6_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_0_1 : PLift (rest 6 0 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_0_1 : rest 6 0 4 = true := vizMemCalc_run_6_0_1.down
theorem row_6_0 : Rows 6 0 1 := single (bind run_6_0_0 run_6_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_2_0 : PLift (rest 20 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_2_0 : rest 20 2 0 = true := vizMemCalc_run_20_2_0.down
theorem row_20_2 : Rows 20 2 3 := single run_20_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_40_0 : PLift (cut 20 40 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_40_0 : cut 20 40 0 8 = true := vizMemCalc_run_20_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_40_1 : PLift (rest 20 40 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_40_1 : rest 20 40 8 = true := vizMemCalc_run_20_40_1.down
theorem row_20_40 : Rows 20 40 41 := single (bind run_20_40_0 run_20_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_5 : PLift (many 22 5 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_22_5 : many 22 5 5 = true := vizMemCalc_run_22_5.down
theorem row_22_5 : Rows 22 5 10 := block run_22_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_26 : PLift (many 25 26 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_26 : many 25 26 3 = true := vizMemCalc_run_25_26.down
theorem row_25_26 : Rows 25 26 29 := block run_25_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_37_0 : PLift (cut 27 37 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_37_0 : cut 27 37 0 9 = true := vizMemCalc_run_27_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_37_1 : PLift (cut 27 37 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_37_1 : cut 27 37 9 4 = true := vizMemCalc_run_27_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_37_2 : PLift (cut 27 37 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_37_2 : cut 27 37 13 9 = true := vizMemCalc_run_27_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_37_3 : PLift (rest 27 37 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_37_3 : rest 27 37 22 = true := vizMemCalc_run_27_37_3.down
theorem row_27_37 : Rows 27 37 38 := single (bind run_27_37_0 (bind run_27_37_1 (bind run_27_37_2 run_27_37_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_11_0 : PLift (rest 28 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_11_0 : rest 28 11 0 = true := vizMemCalc_run_28_11_0.down
theorem row_28_11 : Rows 28 11 12 := single run_28_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_25 : PLift (many 36 25 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_25 : many 36 25 2 = true := vizMemCalc_run_36_25.down
theorem row_36_25 : Rows 36 25 27 := block run_36_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_4 : PLift (many 46 4 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_4 : many 46 4 3 = true := vizMemCalc_run_46_4.down
theorem row_46_4 : Rows 46 4 7 := block run_46_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_61_0 : PLift (cut 47 61 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_61_0 : cut 47 61 0 20 = true := vizMemCalc_run_47_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_61_1 : PLift (rest 47 61 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_61_1 : rest 47 61 20 = true := vizMemCalc_run_47_61_1.down
theorem row_47_61 : Rows 47 61 62 := single (bind run_47_61_0 run_47_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_25_0 : PLift (cut 48 25 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_25_0 : cut 48 25 0 14 = true := vizMemCalc_run_48_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_25_1 : PLift (rest 48 25 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_25_1 : rest 48 25 14 = true := vizMemCalc_run_48_25_1.down
theorem row_48_25 : Rows 48 25 26 := single (bind run_48_25_0 run_48_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_59_0 : PLift (rest 48 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_59_0 : rest 48 59 0 = true := vizMemCalc_run_48_59_0.down
theorem row_48_59 : Rows 48 59 60 := single run_48_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_82_0 : PLift (cut 48 82 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_82_0 : cut 48 82 0 10 = true := vizMemCalc_run_48_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_82_1 : PLift (rest 48 82 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_82_1 : rest 48 82 10 = true := vizMemCalc_run_48_82_1.down
theorem row_48_82 : Rows 48 82 83 := single (bind run_48_82_0 run_48_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_104_0 : PLift (rest 48 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_104_0 : rest 48 104 0 = true := vizMemCalc_run_48_104_0.down
theorem row_48_104 : Rows 48 104 105 := single run_48_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_120_0 : PLift (rest 48 120 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_120_0 : rest 48 120 0 = true := vizMemCalc_run_48_120_0.down
theorem row_48_120 : Rows 48 120 121 := single run_48_120_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_18_0 : PLift (cut 49 18 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_18_0 : cut 49 18 0 13 = true := vizMemCalc_run_49_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_18_1 : PLift (rest 49 18 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_18_1 : rest 49 18 13 = true := vizMemCalc_run_49_18_1.down
theorem row_49_18 : Rows 49 18 19 := single (bind run_49_18_0 run_49_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_63_0 : PLift (cut 49 63 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_63_0 : cut 49 63 0 11 = true := vizMemCalc_run_49_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_63_1 : PLift (cut 49 63 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_63_1 : cut 49 63 11 4 = true := vizMemCalc_run_49_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_63_2 : PLift (rest 49 63 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_63_2 : rest 49 63 15 = true := vizMemCalc_run_49_63_2.down
theorem row_49_63 : Rows 49 63 64 := single (bind run_49_63_0 (bind run_49_63_1 run_49_63_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_47_0 : PLift (cut 50 47 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_47_0 : cut 50 47 0 23 = true := vizMemCalc_run_50_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_47_1 : PLift (rest 50 47 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_47_1 : rest 50 47 23 = true := vizMemCalc_run_50_47_1.down
theorem row_50_47 : Rows 50 47 48 := single (bind run_50_47_0 run_50_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_59_0 : PLift (rest 51 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_59_0 : rest 51 59 0 = true := vizMemCalc_run_51_59_0.down
theorem row_51_59 : Rows 51 59 60 := single run_51_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_109_0 : PLift (cut 51 109 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_109_0 : cut 51 109 0 7 = true := vizMemCalc_run_51_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_109_1 : PLift (rest 51 109 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_109_1 : rest 51 109 7 = true := vizMemCalc_run_51_109_1.down
theorem row_51_109 : Rows 51 109 110 := single (bind run_51_109_0 run_51_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_2_0 : PLift (cut 58 2 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_2_0 : cut 58 2 0 8 = true := vizMemCalc_run_58_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_2_1 : PLift (cut 58 2 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_2_1 : cut 58 2 8 5 = true := vizMemCalc_run_58_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_2_2 : PLift (rest 58 2 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_2_2 : rest 58 2 13 = true := vizMemCalc_run_58_2_2.down
theorem row_58_2 : Rows 58 2 3 := single (bind run_58_2_0 (bind run_58_2_1 run_58_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_27_0 : PLift (cut 58 27 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_27_0 : cut 58 27 0 20 = true := vizMemCalc_run_58_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_27_1 : PLift (cut 58 27 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_27_1 : cut 58 27 20 1 = true := vizMemCalc_run_58_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_27_2 : PLift (cut 58 27 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_27_2 : cut 58 27 21 3 = true := vizMemCalc_run_58_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_27_3 : PLift (cut 58 27 24 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_27_3 : cut 58 27 24 11 = true := vizMemCalc_run_58_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_27_4 : PLift (cut 58 27 35 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_27_4 : cut 58 27 35 3 = true := vizMemCalc_run_58_27_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_27_5 : PLift (rest 58 27 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_27_5 : rest 58 27 38 = true := vizMemCalc_run_58_27_5.down
theorem row_58_27 : Rows 58 27 28 := single (bind run_58_27_0 (bind run_58_27_1 (bind run_58_27_2 (bind run_58_27_3 (bind run_58_27_4 run_58_27_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_31_0 : PLift (cut 58 31 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_31_0 : cut 58 31 0 27 = true := vizMemCalc_run_58_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_31_1 : PLift (cut 58 31 27 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_31_1 : cut 58 31 27 17 = true := vizMemCalc_run_58_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_31_2 : PLift (rest 58 31 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_31_2 : rest 58 31 44 = true := vizMemCalc_run_58_31_2.down
theorem row_58_31 : Rows 58 31 32 := single (bind run_58_31_0 (bind run_58_31_1 run_58_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_67_0 : PLift (cut 58 67 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_67_0 : cut 58 67 0 14 = true := vizMemCalc_run_58_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_67_1 : PLift (rest 58 67 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_67_1 : rest 58 67 14 = true := vizMemCalc_run_58_67_1.down
theorem row_58_67 : Rows 58 67 68 := single (bind run_58_67_0 run_58_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_102_0 : PLift (rest 58 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_102_0 : rest 58 102 0 = true := vizMemCalc_run_58_102_0.down
theorem row_58_102 : Rows 58 102 103 := single run_58_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_114_0 : PLift (rest 58 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_114_0 : rest 58 114 0 = true := vizMemCalc_run_58_114_0.down
theorem row_58_114 : Rows 58 114 115 := single run_58_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_51_0 : PLift (cut 59 51 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_51_0 : cut 59 51 0 39 = true := vizMemCalc_run_59_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_51_1 : PLift (rest 59 51 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_51_1 : rest 59 51 39 = true := vizMemCalc_run_59_51_1.down
theorem row_59_51 : Rows 59 51 52 := single (bind run_59_51_0 run_59_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_115_0 : PLift (cut 59 115 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_115_0 : cut 59 115 0 7 = true := vizMemCalc_run_59_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_115_1 : PLift (cut 59 115 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_115_1 : cut 59 115 7 4 = true := vizMemCalc_run_59_115_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_115_2 : PLift (rest 59 115 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_115_2 : rest 59 115 11 = true := vizMemCalc_run_59_115_2.down
theorem row_59_115 : Rows 59 115 116 := single (bind run_59_115_0 (bind run_59_115_1 run_59_115_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_123_0 : PLift (rest 59 123 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_123_0 : rest 59 123 0 = true := vizMemCalc_run_59_123_0.down
theorem row_59_123 : Rows 59 123 124 := single run_59_123_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_24 : PLift (many 61 24 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_24 : many 61 24 3 = true := vizMemCalc_run_61_24.down
theorem row_61_24 : Rows 61 24 27 := block run_61_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_39_0 : PLift (cut 63 39 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_39_0 : cut 63 39 0 7 = true := vizMemCalc_run_63_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_39_1 : PLift (rest 63 39 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_39_1 : rest 63 39 7 = true := vizMemCalc_run_63_39_1.down
theorem row_63_39 : Rows 63 39 40 := single (bind run_63_39_0 run_63_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_17_0 : PLift (cut 66 17 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_66_17_0 : cut 66 17 0 5 = true := vizMemCalc_run_66_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_17_1 : PLift (rest 66 17 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_17_1 : rest 66 17 5 = true := vizMemCalc_run_66_17_1.down
theorem row_66_17 : Rows 66 17 18 := single (bind run_66_17_0 run_66_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_18 : PLift (many 66 18 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_18 : many 66 18 6 = true := vizMemCalc_run_66_18.down
theorem row_66_18 : Rows 66 18 24 := block run_66_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_100_0 : PLift (rest 69 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_100_0 : rest 69 100 0 = true := vizMemCalc_run_69_100_0.down
theorem row_69_100 : Rows 69 100 101 := single run_69_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_42_0 : PLift (cut 70 42 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_42_0 : cut 70 42 0 20 = true := vizMemCalc_run_70_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_42_1 : PLift (cut 70 42 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_42_1 : cut 70 42 20 14 = true := vizMemCalc_run_70_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_42_2 : PLift (rest 70 42 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_42_2 : rest 70 42 34 = true := vizMemCalc_run_70_42_2.down
theorem row_70_42 : Rows 70 42 43 := single (bind run_70_42_0 (bind run_70_42_1 run_70_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_69_0 : PLift (rest 70 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_69_0 : rest 70 69 0 = true := vizMemCalc_run_70_69_0.down
theorem row_70_69 : Rows 70 69 70 := single run_70_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_48_0 : PLift (rest 71 48 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_48_0 : rest 71 48 0 = true := vizMemCalc_run_71_48_0.down
theorem row_71_48 : Rows 71 48 49 := single run_71_48_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_96 : PLift (many 71 96 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_96 : many 71 96 4 = true := vizMemCalc_run_71_96.down
theorem row_71_96 : Rows 71 96 100 := block run_71_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_90_0 : PLift (cut 72 90 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_90_0 : cut 72 90 0 8 = true := vizMemCalc_run_72_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_90_1 : PLift (cut 72 90 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_90_1 : cut 72 90 8 3 = true := vizMemCalc_run_72_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_90_2 : PLift (cut 72 90 11 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_90_2 : cut 72 90 11 2 = true := vizMemCalc_run_72_90_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_90_3 : PLift (cut 72 90 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_90_3 : cut 72 90 13 7 = true := vizMemCalc_run_72_90_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_90_4 : PLift (cut 72 90 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_90_4 : cut 72 90 20 5 = true := vizMemCalc_run_72_90_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_90_5 : PLift (rest 72 90 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_90_5 : rest 72 90 25 = true := vizMemCalc_run_72_90_5.down
theorem row_72_90 : Rows 72 90 91 := single (bind run_72_90_0 (bind run_72_90_1 (bind run_72_90_2 (bind run_72_90_3 (bind run_72_90_4 run_72_90_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_53_0 : PLift (cut 73 53 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_53_0 : cut 73 53 0 23 = true := vizMemCalc_run_73_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_53_1 : PLift (cut 73 53 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_53_1 : cut 73 53 23 9 = true := vizMemCalc_run_73_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_53_2 : PLift (rest 73 53 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_53_2 : rest 73 53 32 = true := vizMemCalc_run_73_53_2.down
theorem row_73_53 : Rows 73 53 54 := single (bind run_73_53_0 (bind run_73_53_1 run_73_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_71_0 : PLift (cut 73 71 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_71_0 : cut 73 71 0 11 = true := vizMemCalc_run_73_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_71_1 : PLift (rest 73 71 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_71_1 : rest 73 71 11 = true := vizMemCalc_run_73_71_1.down
theorem row_73_71 : Rows 73 71 72 := single (bind run_73_71_0 run_73_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_3_0 : PLift (rest 74 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_3_0 : rest 74 3 0 = true := vizMemCalc_run_74_3_0.down
theorem row_74_3 : Rows 74 3 4 := single run_74_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_84_0 : PLift (cut 75 84 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_84_0 : cut 75 84 0 4 = true := vizMemCalc_run_75_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_84_1 : PLift (cut 75 84 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_84_1 : cut 75 84 4 3 = true := vizMemCalc_run_75_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_84_2 : PLift (cut 75 84 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_84_2 : cut 75 84 7 2 = true := vizMemCalc_run_75_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_84_3 : PLift (cut 75 84 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_84_3 : cut 75 84 9 10 = true := vizMemCalc_run_75_84_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_84_4 : PLift (rest 75 84 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_84_4 : rest 75 84 19 = true := vizMemCalc_run_75_84_4.down
theorem row_75_84 : Rows 75 84 85 := single (bind run_75_84_0 (bind run_75_84_1 (bind run_75_84_2 (bind run_75_84_3 run_75_84_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_88_0 : PLift (cut 75 88 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_88_0 : cut 75 88 0 8 = true := vizMemCalc_run_75_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_88_1 : PLift (cut 75 88 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_88_1 : cut 75 88 8 7 = true := vizMemCalc_run_75_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_88_2 : PLift (cut 75 88 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_88_2 : cut 75 88 15 9 = true := vizMemCalc_run_75_88_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_88_3 : PLift (rest 75 88 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_88_3 : rest 75 88 24 = true := vizMemCalc_run_75_88_3.down
theorem row_75_88 : Rows 75 88 89 := single (bind run_75_88_0 (bind run_75_88_1 (bind run_75_88_2 run_75_88_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_69_0 : PLift (cut 76 69 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_69_0 : cut 76 69 0 12 = true := vizMemCalc_run_76_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_69_1 : PLift (cut 76 69 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_69_1 : cut 76 69 12 4 = true := vizMemCalc_run_76_69_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_69_2 : PLift (cut 76 69 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_69_2 : cut 76 69 16 4 = true := vizMemCalc_run_76_69_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_69_3 : PLift (rest 76 69 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_69_3 : rest 76 69 20 = true := vizMemCalc_run_76_69_3.down
theorem row_76_69 : Rows 76 69 70 := single (bind run_76_69_0 (bind run_76_69_1 (bind run_76_69_2 run_76_69_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_32_0 : PLift (cut 80 32 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_32_0 : cut 80 32 0 9 = true := vizMemCalc_run_80_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_32_1 : PLift (cut 80 32 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_32_1 : cut 80 32 9 5 = true := vizMemCalc_run_80_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_32_2 : PLift (cut 80 32 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_32_2 : cut 80 32 14 6 = true := vizMemCalc_run_80_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_32_3 : PLift (cut 80 32 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_32_3 : cut 80 32 20 3 = true := vizMemCalc_run_80_32_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_32_4 : PLift (cut 80 32 23 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_32_4 : cut 80 32 23 10 = true := vizMemCalc_run_80_32_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_32_5 : PLift (cut 80 32 33 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_32_5 : cut 80 32 33 1 = true := vizMemCalc_run_80_32_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_32_6 : PLift (rest 80 32 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_32_6 : rest 80 32 34 = true := vizMemCalc_run_80_32_6.down
theorem row_80_32 : Rows 80 32 33 := single (bind run_80_32_0 (bind run_80_32_1 (bind run_80_32_2 (bind run_80_32_3 (bind run_80_32_4 (bind run_80_32_5 run_80_32_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_32_0 : PLift (cut 81 32 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_32_0 : cut 81 32 0 14 = true := vizMemCalc_run_81_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_32_1 : PLift (cut 81 32 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_32_1 : cut 81 32 14 7 = true := vizMemCalc_run_81_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_32_2 : PLift (rest 81 32 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_32_2 : rest 81 32 21 = true := vizMemCalc_run_81_32_2.down
theorem row_81_32 : Rows 81 32 33 := single (bind run_81_32_0 (bind run_81_32_1 run_81_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_50_0 : PLift (rest 81 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_50_0 : rest 81 50 0 = true := vizMemCalc_run_81_50_0.down
theorem row_81_50 : Rows 81 50 51 := single run_81_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_96_0 : PLift (cut 82 96 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_96_0 : cut 82 96 0 5 = true := vizMemCalc_run_82_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_96_1 : PLift (rest 82 96 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_96_1 : rest 82 96 5 = true := vizMemCalc_run_82_96_1.down
theorem row_82_96 : Rows 82 96 97 := single (bind run_82_96_0 run_82_96_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_15_0 : PLift (cut 84 15 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_15_0 : cut 84 15 0 7 = true := vizMemCalc_run_84_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_15_1 : PLift (cut 84 15 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_15_1 : cut 84 15 7 1 = true := vizMemCalc_run_84_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_15_2 : PLift (cut 84 15 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_15_2 : cut 84 15 8 5 = true := vizMemCalc_run_84_15_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_15_3 : PLift (rest 84 15 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_15_3 : rest 84 15 13 = true := vizMemCalc_run_84_15_3.down
theorem row_84_15 : Rows 84 15 16 := single (bind run_84_15_0 (bind run_84_15_1 (bind run_84_15_2 run_84_15_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_48_0 : PLift (cut 84 48 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_48_0 : cut 84 48 0 18 = true := vizMemCalc_run_84_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_48_1 : PLift (cut 84 48 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_48_1 : cut 84 48 18 2 = true := vizMemCalc_run_84_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_48_2 : PLift (cut 84 48 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_48_2 : cut 84 48 20 1 = true := vizMemCalc_run_84_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_48_3 : PLift (cut 84 48 21 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_48_3 : cut 84 48 21 13 = true := vizMemCalc_run_84_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_48_4 : PLift (rest 84 48 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_48_4 : rest 84 48 34 = true := vizMemCalc_run_84_48_4.down
theorem row_84_48 : Rows 84 48 49 := single (bind run_84_48_0 (bind run_84_48_1 (bind run_84_48_2 (bind run_84_48_3 run_84_48_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_99_0 : PLift (rest 84 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_99_0 : rest 84 99 0 = true := vizMemCalc_run_84_99_0.down
theorem row_84_99 : Rows 84 99 100 := single run_84_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_17_0 : PLift (cut 87 17 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_17_0 : cut 87 17 0 6 = true := vizMemCalc_run_87_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_17_1 : PLift (cut 87 17 6 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_17_1 : cut 87 17 6 10 = true := vizMemCalc_run_87_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_17_2 : PLift (rest 87 17 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_17_2 : rest 87 17 16 = true := vizMemCalc_run_87_17_2.down
theorem row_87_17 : Rows 87 17 18 := single (bind run_87_17_0 (bind run_87_17_1 run_87_17_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_72_0 : PLift (cut 88 72 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_72_0 : cut 88 72 0 10 = true := vizMemCalc_run_88_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_72_1 : PLift (rest 88 72 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_72_1 : rest 88 72 10 = true := vizMemCalc_run_88_72_1.down
theorem row_88_72 : Rows 88 72 73 := single (bind run_88_72_0 run_88_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_60_0 : PLift (cut 89 60 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_60_0 : cut 89 60 0 24 = true := vizMemCalc_run_89_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_60_1 : PLift (cut 89 60 24 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_60_1 : cut 89 60 24 9 = true := vizMemCalc_run_89_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_60_2 : PLift (rest 89 60 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_60_2 : rest 89 60 33 = true := vizMemCalc_run_89_60_2.down
theorem row_89_60 : Rows 89 60 61 := single (bind run_89_60_0 (bind run_89_60_1 run_89_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_85_0 : PLift (cut 90 85 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_85_0 : cut 90 85 0 10 = true := vizMemCalc_run_90_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_85_1 : PLift (cut 90 85 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_85_1 : cut 90 85 10 6 = true := vizMemCalc_run_90_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_85_2 : PLift (cut 90 85 16 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_85_2 : cut 90 85 16 8 = true := vizMemCalc_run_90_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_85_3 : PLift (rest 90 85 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_85_3 : rest 90 85 24 = true := vizMemCalc_run_90_85_3.down
theorem row_90_85 : Rows 90 85 86 := single (bind run_90_85_0 (bind run_90_85_1 (bind run_90_85_2 run_90_85_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_34_0 : PLift (cut 97 34 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_34_0 : cut 97 34 0 25 = true := vizMemCalc_run_97_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_34_1 : PLift (rest 97 34 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_34_1 : rest 97 34 25 = true := vizMemCalc_run_97_34_1.down
theorem row_97_34 : Rows 97 34 35 := single (bind run_97_34_0 run_97_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_53_0 : PLift (cut 97 53 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_53_0 : cut 97 53 0 10 = true := vizMemCalc_run_97_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_53_1 : PLift (cut 97 53 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_53_1 : cut 97 53 10 11 = true := vizMemCalc_run_97_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_53_2 : PLift (cut 97 53 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_53_2 : cut 97 53 21 8 = true := vizMemCalc_run_97_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_53_3 : PLift (rest 97 53 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_53_3 : rest 97 53 29 = true := vizMemCalc_run_97_53_3.down
theorem row_97_53 : Rows 97 53 54 := single (bind run_97_53_0 (bind run_97_53_1 (bind run_97_53_2 run_97_53_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_107_0 : PLift (rest 97 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_107_0 : rest 97 107 0 = true := vizMemCalc_run_97_107_0.down
theorem row_97_107 : Rows 97 107 108 := single run_97_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_14_0 : PLift (rest 98 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_14_0 : rest 98 14 0 = true := vizMemCalc_run_98_14_0.down
theorem row_98_14 : Rows 98 14 15 := single run_98_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_82_0 : PLift (cut 98 82 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_82_0 : cut 98 82 0 16 = true := vizMemCalc_run_98_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_82_1 : PLift (rest 98 82 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_82_1 : rest 98 82 16 = true := vizMemCalc_run_98_82_1.down
theorem row_98_82 : Rows 98 82 83 := single (bind run_98_82_0 run_98_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_10_0 : PLift (cut 100 10 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_10_0 : cut 100 10 0 1 = true := vizMemCalc_run_100_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_10_1 : PLift (cut 100 10 1 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_10_1 : cut 100 10 1 3 = true := vizMemCalc_run_100_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_10_2 : PLift (cut 100 10 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_10_2 : cut 100 10 4 5 = true := vizMemCalc_run_100_10_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_10_3 : PLift (rest 100 10 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_10_3 : rest 100 10 9 = true := vizMemCalc_run_100_10_3.down
theorem row_100_10 : Rows 100 10 11 := single (bind run_100_10_0 (bind run_100_10_1 (bind run_100_10_2 run_100_10_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_1_0 : PLift (rest 101 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_1_0 : rest 101 1 0 = true := vizMemCalc_run_101_1_0.down
theorem row_101_1 : Rows 101 1 2 := single run_101_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_47_0 : PLift (cut 101 47 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_47_0 : cut 101 47 0 7 = true := vizMemCalc_run_101_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_47_1 : PLift (cut 101 47 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_47_1 : cut 101 47 7 10 = true := vizMemCalc_run_101_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_47_2 : PLift (cut 101 47 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_47_2 : cut 101 47 17 6 = true := vizMemCalc_run_101_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_47_3 : PLift (cut 101 47 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_47_3 : cut 101 47 23 4 = true := vizMemCalc_run_101_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_47_4 : PLift (rest 101 47 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_47_4 : rest 101 47 27 = true := vizMemCalc_run_101_47_4.down
theorem row_101_47 : Rows 101 47 48 := single (bind run_101_47_0 (bind run_101_47_1 (bind run_101_47_2 (bind run_101_47_3 run_101_47_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_32_0 : PLift (rest 103 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_32_0 : rest 103 32 0 = true := vizMemCalc_run_103_32_0.down
theorem row_103_32 : Rows 103 32 33 := single run_103_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_0 : PLift (cut 105 94 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_94_0 : cut 105 94 0 6 = true := vizMemCalc_run_105_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_1 : PLift (cut 105 94 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_94_1 : cut 105 94 6 1 = true := vizMemCalc_run_105_94_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_2 : PLift (cut 105 94 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_94_2 : cut 105 94 7 2 = true := vizMemCalc_run_105_94_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_3 : PLift (cut 105 94 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_94_3 : cut 105 94 9 7 = true := vizMemCalc_run_105_94_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_4 : PLift (cut 105 94 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_94_4 : cut 105 94 16 1 = true := vizMemCalc_run_105_94_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_5 : PLift (cut 105 94 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_94_5 : cut 105 94 17 1 = true := vizMemCalc_run_105_94_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_6 : PLift (cut 105 94 18 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_94_6 : cut 105 94 18 1 = true := vizMemCalc_run_105_94_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_94_7 : PLift (rest 105 94 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_94_7 : rest 105 94 19 = true := vizMemCalc_run_105_94_7.down
theorem row_105_94 : Rows 105 94 95 := single (bind run_105_94_0 (bind run_105_94_1 (bind run_105_94_2 (bind run_105_94_3 (bind run_105_94_4 (bind run_105_94_5 (bind run_105_94_6 run_105_94_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_35 : PLift (many 109 35 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_35 : many 109 35 3 = true := vizMemCalc_run_109_35.down
theorem row_109_35 : Rows 109 35 38 := block run_109_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_48_0 : PLift (rest 109 48 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_48_0 : rest 109 48 0 = true := vizMemCalc_run_109_48_0.down
theorem row_109_48 : Rows 109 48 49 := single run_109_48_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_111_22 : PLift (many 111 22 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_111_22 : many 111 22 2 = true := vizMemCalc_run_111_22.down
theorem row_111_22 : Rows 111 22 24 := block run_111_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_19 : PLift (many 115 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_19 : many 115 19 2 = true := vizMemCalc_run_115_19.down
theorem row_115_19 : Rows 115 19 21 := block run_115_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_6_0 : PLift (cut 123 6 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_6_0 : cut 123 6 0 2 = true := vizMemCalc_run_123_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_6_1 : PLift (rest 123 6 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_6_1 : rest 123 6 2 = true := vizMemCalc_run_123_6_1.down
theorem row_123_6 : Rows 123 6 7 := single (bind run_123_6_0 run_123_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_44_0 : PLift (cut 124 44 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_44_0 : cut 124 44 0 16 = true := vizMemCalc_run_124_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_44_1 : PLift (rest 124 44 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_44_1 : rest 124 44 16 = true := vizMemCalc_run_124_44_1.down
theorem row_124_44 : Rows 124 44 45 := single (bind run_124_44_0 run_124_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_62_0 : PLift (cut 124 62 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_62_0 : cut 124 62 0 7 = true := vizMemCalc_run_124_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_62_1 : PLift (rest 124 62 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_62_1 : rest 124 62 7 = true := vizMemCalc_run_124_62_1.down
theorem row_124_62 : Rows 124 62 63 := single (bind run_124_62_0 run_124_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_33_0 : PLift (cut 125 33 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_33_0 : cut 125 33 0 25 = true := vizMemCalc_run_125_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_33_1 : PLift (rest 125 33 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_33_1 : rest 125 33 25 = true := vizMemCalc_run_125_33_1.down
theorem row_125_33 : Rows 125 33 34 := single (bind run_125_33_0 run_125_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_1 : PLift (many 127 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_1 : many 127 1 2 = true := vizMemCalc_run_127_1.down
theorem row_127_1 : Rows 127 1 3 := block run_127_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_33_0 : PLift (cut 128 33 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_33_0 : cut 128 33 0 19 = true := vizMemCalc_run_128_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_33_1 : PLift (rest 128 33 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_33_1 : rest 128 33 19 = true := vizMemCalc_run_128_33_1.down
theorem row_128_33 : Rows 128 33 34 := single (bind run_128_33_0 run_128_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_128_0 : PLift (cut 129 128 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_128_0 : cut 129 128 0 9 = true := vizMemCalc_run_129_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_128_1 : PLift (cut 129 128 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_128_1 : cut 129 128 9 4 = true := vizMemCalc_run_129_128_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_128_2 : PLift (rest 129 128 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_128_2 : rest 129 128 13 = true := vizMemCalc_run_129_128_2.down
theorem row_129_128 : Rows 129 128 129 := single (bind run_129_128_0 (bind run_129_128_1 run_129_128_2))


end KTen.SupportBatch
