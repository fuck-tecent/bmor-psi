import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_9_0 : PLift (many 9 0 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_9_0 : many 9 0 9 = true := vizMemCalc_run_9_0.down
theorem row_9_0 : Rows 9 0 9 := block run_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_24_0 : PLift (cut 22 24 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_22_24_0 : cut 22 24 0 10 = true := vizMemCalc_run_22_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_24_1 : PLift (rest 22 24 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_22_24_1 : rest 22 24 10 = true := vizMemCalc_run_22_24_1.down
theorem row_22_24 : Rows 22 24 25 := single (bind run_22_24_0 run_22_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_15_0 : PLift (rest 28 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_15_0 : rest 28 15 0 = true := vizMemCalc_run_28_15_0.down
theorem row_28_15 : Rows 28 15 16 := single run_28_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_33_0 : PLift (many 33 0 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_33_0 : many 33 0 7 = true := vizMemCalc_run_33_0.down
theorem row_33_0 : Rows 33 0 7 := block run_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_21_0 : PLift (rest 37 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_21_0 : rest 37 21 0 = true := vizMemCalc_run_37_21_0.down
theorem row_37_21 : Rows 37 21 22 := single run_37_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_8_0 : PLift (cut 46 8 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_8_0 : cut 46 8 0 13 = true := vizMemCalc_run_46_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_8_1 : PLift (rest 46 8 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_8_1 : rest 46 8 13 = true := vizMemCalc_run_46_8_1.down
theorem row_46_8 : Rows 46 8 9 := single (bind run_46_8_0 run_46_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_63_0 : PLift (cut 46 63 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_63_0 : cut 46 63 0 1 = true := vizMemCalc_run_46_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_63_1 : PLift (cut 46 63 1 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_63_1 : cut 46 63 1 9 = true := vizMemCalc_run_46_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_63_2 : PLift (rest 46 63 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_63_2 : rest 46 63 10 = true := vizMemCalc_run_46_63_2.down
theorem row_46_63 : Rows 46 63 64 := single (bind run_46_63_0 (bind run_46_63_1 run_46_63_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_103_0 : PLift (cut 46 103 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_103_0 : cut 46 103 0 6 = true := vizMemCalc_run_46_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_103_1 : PLift (cut 46 103 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_103_1 : cut 46 103 6 2 = true := vizMemCalc_run_46_103_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_103_2 : PLift (rest 46 103 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_103_2 : rest 46 103 8 = true := vizMemCalc_run_46_103_2.down
theorem row_46_103 : Rows 46 103 104 := single (bind run_46_103_0 (bind run_46_103_1 run_46_103_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_4 : PLift (many 47 4 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_4 : many 47 4 4 = true := vizMemCalc_run_47_4.down
theorem row_47_4 : Rows 47 4 8 := block run_47_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_53_0 : PLift (cut 49 53 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_53_0 : cut 49 53 0 12 = true := vizMemCalc_run_49_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_53_1 : PLift (cut 49 53 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_53_1 : cut 49 53 12 5 = true := vizMemCalc_run_49_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_53_2 : PLift (cut 49 53 17 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_53_2 : cut 49 53 17 8 = true := vizMemCalc_run_49_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_53_3 : PLift (cut 49 53 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_53_3 : cut 49 53 25 8 = true := vizMemCalc_run_49_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_53_4 : PLift (rest 49 53 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_53_4 : rest 49 53 33 = true := vizMemCalc_run_49_53_4.down
theorem row_49_53 : Rows 49 53 54 := single (bind run_49_53_0 (bind run_49_53_1 (bind run_49_53_2 (bind run_49_53_3 run_49_53_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_13_0 : PLift (cut 50 13 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_13_0 : cut 50 13 0 34 = true := vizMemCalc_run_50_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_13_1 : PLift (rest 50 13 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_13_1 : rest 50 13 34 = true := vizMemCalc_run_50_13_1.down
theorem row_50_13 : Rows 50 13 14 := single (bind run_50_13_0 run_50_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_27_0 : PLift (cut 51 27 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_27_0 : cut 51 27 0 12 = true := vizMemCalc_run_51_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_27_1 : PLift (cut 51 27 12 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_27_1 : cut 51 27 12 19 = true := vizMemCalc_run_51_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_27_2 : PLift (rest 51 27 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_27_2 : rest 51 27 31 = true := vizMemCalc_run_51_27_2.down
theorem row_51_27 : Rows 51 27 28 := single (bind run_51_27_0 (bind run_51_27_1 run_51_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_40_0 : PLift (cut 51 40 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_40_0 : cut 51 40 0 16 = true := vizMemCalc_run_51_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_40_1 : PLift (cut 51 40 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_40_1 : cut 51 40 16 5 = true := vizMemCalc_run_51_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_40_2 : PLift (rest 51 40 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_40_2 : rest 51 40 21 = true := vizMemCalc_run_51_40_2.down
theorem row_51_40 : Rows 51 40 41 := single (bind run_51_40_0 (bind run_51_40_1 run_51_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_114_0 : PLift (cut 52 114 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_114_0 : cut 52 114 0 10 = true := vizMemCalc_run_52_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_114_1 : PLift (rest 52 114 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_114_1 : rest 52 114 10 = true := vizMemCalc_run_52_114_1.down
theorem row_52_114 : Rows 52 114 115 := single (bind run_52_114_0 run_52_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_36_0 : PLift (cut 54 36 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_36_0 : cut 54 36 0 30 = true := vizMemCalc_run_54_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_36_1 : PLift (rest 54 36 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_36_1 : rest 54 36 30 = true := vizMemCalc_run_54_36_1.down
theorem row_54_36 : Rows 54 36 37 := single (bind run_54_36_0 run_54_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_65_0 : PLift (rest 54 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_65_0 : rest 54 65 0 = true := vizMemCalc_run_54_65_0.down
theorem row_54_65 : Rows 54 65 66 := single run_54_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_88_0 : PLift (rest 54 88 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_88_0 : rest 54 88 0 = true := vizMemCalc_run_54_88_0.down
theorem row_54_88 : Rows 54 88 89 := single run_54_88_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_18 : PLift (many 55 18 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_18 : many 55 18 3 = true := vizMemCalc_run_55_18.down
theorem row_55_18 : Rows 55 18 21 := block run_55_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_4_0 : PLift (cut 58 4 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_4_0 : cut 58 4 0 8 = true := vizMemCalc_run_58_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_4_1 : PLift (rest 58 4 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_4_1 : rest 58 4 8 = true := vizMemCalc_run_58_4_1.down
theorem row_58_4 : Rows 58 4 5 := single (bind run_58_4_0 run_58_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_12_0 : PLift (rest 58 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_12_0 : rest 58 12 0 = true := vizMemCalc_run_58_12_0.down
theorem row_58_12 : Rows 58 12 13 := single run_58_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_15_0 : PLift (cut 58 15 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_15_0 : cut 58 15 0 18 = true := vizMemCalc_run_58_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_15_1 : PLift (rest 58 15 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_15_1 : rest 58 15 18 = true := vizMemCalc_run_58_15_1.down
theorem row_58_15 : Rows 58 15 16 := single (bind run_58_15_0 run_58_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_72_0 : PLift (rest 58 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_72_0 : rest 58 72 0 = true := vizMemCalc_run_58_72_0.down
theorem row_58_72 : Rows 58 72 73 := single run_58_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_64_0 : PLift (cut 59 64 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_64_0 : cut 59 64 0 15 = true := vizMemCalc_run_59_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_64_1 : PLift (rest 59 64 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_64_1 : rest 59 64 15 = true := vizMemCalc_run_59_64_1.down
theorem row_59_64 : Rows 59 64 65 := single (bind run_59_64_0 run_59_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_5_0 : PLift (rest 63 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_5_0 : rest 63 5 0 = true := vizMemCalc_run_63_5_0.down
theorem row_63_5 : Rows 63 5 6 := single run_63_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_17_0 : PLift (cut 67 17 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_17_0 : cut 67 17 0 11 = true := vizMemCalc_run_67_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_17_1 : PLift (rest 67 17 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_17_1 : rest 67 17 11 = true := vizMemCalc_run_67_17_1.down
theorem row_67_17 : Rows 67 17 18 := single (bind run_67_17_0 run_67_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_27_0 : PLift (rest 67 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_27_0 : rest 67 27 0 = true := vizMemCalc_run_67_27_0.down
theorem row_67_27 : Rows 67 27 28 := single run_67_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_17 : PLift (many 69 17 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_17 : many 69 17 2 = true := vizMemCalc_run_69_17.down
theorem row_69_17 : Rows 69 17 19 := block run_69_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_43_0 : PLift (cut 69 43 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_43_0 : cut 69 43 0 3 = true := vizMemCalc_run_69_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_43_1 : PLift (cut 69 43 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_43_1 : cut 69 43 3 6 = true := vizMemCalc_run_69_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_43_2 : PLift (cut 69 43 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_43_2 : cut 69 43 9 6 = true := vizMemCalc_run_69_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_43_3 : PLift (cut 69 43 15 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_43_3 : cut 69 43 15 1 = true := vizMemCalc_run_69_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_43_4 : PLift (cut 69 43 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_43_4 : cut 69 43 16 1 = true := vizMemCalc_run_69_43_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_43_5 : PLift (cut 69 43 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_43_5 : cut 69 43 17 10 = true := vizMemCalc_run_69_43_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_43_6 : PLift (rest 69 43 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_43_6 : rest 69 43 27 = true := vizMemCalc_run_69_43_6.down
theorem row_69_43 : Rows 69 43 44 := single (bind run_69_43_0 (bind run_69_43_1 (bind run_69_43_2 (bind run_69_43_3 (bind run_69_43_4 (bind run_69_43_5 run_69_43_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_31_0 : PLift (cut 70 31 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_31_0 : cut 70 31 0 22 = true := vizMemCalc_run_70_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_31_1 : PLift (rest 70 31 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_31_1 : rest 70 31 22 = true := vizMemCalc_run_70_31_1.down
theorem row_70_31 : Rows 70 31 32 := single (bind run_70_31_0 run_70_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_103_0 : PLift (rest 71 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_103_0 : rest 71 103 0 = true := vizMemCalc_run_71_103_0.down
theorem row_71_103 : Rows 71 103 104 := single run_71_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_33_0 : PLift (cut 72 33 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_33_0 : cut 72 33 0 14 = true := vizMemCalc_run_72_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_33_1 : PLift (cut 72 33 14 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_33_1 : cut 72 33 14 16 = true := vizMemCalc_run_72_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_33_2 : PLift (rest 72 33 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_33_2 : rest 72 33 30 = true := vizMemCalc_run_72_33_2.down
theorem row_72_33 : Rows 72 33 34 := single (bind run_72_33_0 (bind run_72_33_1 run_72_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_1_0 : PLift (rest 73 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_1_0 : rest 73 1 0 = true := vizMemCalc_run_73_1_0.down
theorem row_73_1 : Rows 73 1 2 := single run_73_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_85_0 : PLift (cut 73 85 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_85_0 : cut 73 85 0 16 = true := vizMemCalc_run_73_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_85_1 : PLift (cut 73 85 16 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_85_1 : cut 73 85 16 10 = true := vizMemCalc_run_73_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_85_2 : PLift (rest 73 85 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_85_2 : rest 73 85 26 = true := vizMemCalc_run_73_85_2.down
theorem row_73_85 : Rows 73 85 86 := single (bind run_73_85_0 (bind run_73_85_1 run_73_85_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_53_0 : PLift (cut 74 53 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_53_0 : cut 74 53 0 15 = true := vizMemCalc_run_74_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_53_1 : PLift (cut 74 53 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_53_1 : cut 74 53 15 14 = true := vizMemCalc_run_74_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_53_2 : PLift (cut 74 53 29 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_53_2 : cut 74 53 29 16 = true := vizMemCalc_run_74_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_53_3 : PLift (rest 74 53 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_53_3 : rest 74 53 45 = true := vizMemCalc_run_74_53_3.down
theorem row_74_53 : Rows 74 53 54 := single (bind run_74_53_0 (bind run_74_53_1 (bind run_74_53_2 run_74_53_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_81_0 : PLift (cut 74 81 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_81_0 : cut 74 81 0 9 = true := vizMemCalc_run_74_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_81_1 : PLift (cut 74 81 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_81_1 : cut 74 81 9 5 = true := vizMemCalc_run_74_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_81_2 : PLift (cut 74 81 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_81_2 : cut 74 81 14 10 = true := vizMemCalc_run_74_81_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_81_3 : PLift (rest 74 81 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_81_3 : rest 74 81 24 = true := vizMemCalc_run_74_81_3.down
theorem row_74_81 : Rows 74 81 82 := single (bind run_74_81_0 (bind run_74_81_1 (bind run_74_81_2 run_74_81_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_79_0 : PLift (cut 75 79 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_79_0 : cut 75 79 0 8 = true := vizMemCalc_run_75_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_79_1 : PLift (cut 75 79 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_79_1 : cut 75 79 8 4 = true := vizMemCalc_run_75_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_79_2 : PLift (cut 75 79 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_79_2 : cut 75 79 12 9 = true := vizMemCalc_run_75_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_79_3 : PLift (cut 75 79 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_79_3 : cut 75 79 21 4 = true := vizMemCalc_run_75_79_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_79_4 : PLift (rest 75 79 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_79_4 : rest 75 79 25 = true := vizMemCalc_run_75_79_4.down
theorem row_75_79 : Rows 75 79 80 := single (bind run_75_79_0 (bind run_75_79_1 (bind run_75_79_2 (bind run_75_79_3 run_75_79_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_121_0 : PLift (cut 76 121 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_121_0 : cut 76 121 0 5 = true := vizMemCalc_run_76_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_121_1 : PLift (cut 76 121 5 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_121_1 : cut 76 121 5 8 = true := vizMemCalc_run_76_121_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_121_2 : PLift (rest 76 121 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_121_2 : rest 76 121 13 = true := vizMemCalc_run_76_121_2.down
theorem row_76_121 : Rows 76 121 122 := single (bind run_76_121_0 (bind run_76_121_1 run_76_121_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_122_0 : PLift (cut 76 122 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_122_0 : cut 76 122 0 11 = true := vizMemCalc_run_76_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_122_1 : PLift (rest 76 122 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_122_1 : rest 76 122 11 = true := vizMemCalc_run_76_122_1.down
theorem row_76_122 : Rows 76 122 123 := single (bind run_76_122_0 run_76_122_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_21_0 : PLift (cut 78 21 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_21_0 : cut 78 21 0 7 = true := vizMemCalc_run_78_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_21_1 : PLift (cut 78 21 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_21_1 : cut 78 21 7 3 = true := vizMemCalc_run_78_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_21_2 : PLift (cut 78 21 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_21_2 : cut 78 21 10 3 = true := vizMemCalc_run_78_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_21_3 : PLift (rest 78 21 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_21_3 : rest 78 21 13 = true := vizMemCalc_run_78_21_3.down
theorem row_78_21 : Rows 78 21 22 := single (bind run_78_21_0 (bind run_78_21_1 (bind run_78_21_2 run_78_21_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_84_0 : PLift (cut 80 84 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_84_0 : cut 80 84 0 21 = true := vizMemCalc_run_80_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_84_1 : PLift (rest 80 84 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_84_1 : rest 80 84 21 = true := vizMemCalc_run_80_84_1.down
theorem row_80_84 : Rows 80 84 85 := single (bind run_80_84_0 run_80_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_53_0 : PLift (rest 81 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_53_0 : rest 81 53 0 = true := vizMemCalc_run_81_53_0.down
theorem row_81_53 : Rows 81 53 54 := single run_81_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_90_0 : PLift (rest 82 90 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_90_0 : rest 82 90 0 = true := vizMemCalc_run_82_90_0.down
theorem row_82_90 : Rows 82 90 91 := single run_82_90_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_112_0 : PLift (rest 82 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_112_0 : rest 82 112 0 = true := vizMemCalc_run_82_112_0.down
theorem row_82_112 : Rows 82 112 113 := single run_82_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_6_0 : PLift (cut 85 6 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_6_0 : cut 85 6 0 3 = true := vizMemCalc_run_85_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_6_1 : PLift (cut 85 6 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_6_1 : cut 85 6 3 1 = true := vizMemCalc_run_85_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_6_2 : PLift (cut 85 6 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_6_2 : cut 85 6 4 1 = true := vizMemCalc_run_85_6_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_6_3 : PLift (cut 85 6 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_6_3 : cut 85 6 5 3 = true := vizMemCalc_run_85_6_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_6_4 : PLift (rest 85 6 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_6_4 : rest 85 6 8 = true := vizMemCalc_run_85_6_4.down
theorem row_85_6 : Rows 85 6 7 := single (bind run_85_6_0 (bind run_85_6_1 (bind run_85_6_2 (bind run_85_6_3 run_85_6_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_44_0 : PLift (cut 85 44 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_44_0 : cut 85 44 0 5 = true := vizMemCalc_run_85_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_44_1 : PLift (cut 85 44 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_44_1 : cut 85 44 5 1 = true := vizMemCalc_run_85_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_44_2 : PLift (cut 85 44 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_44_2 : cut 85 44 6 1 = true := vizMemCalc_run_85_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_44_3 : PLift (rest 85 44 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_44_3 : rest 85 44 7 = true := vizMemCalc_run_85_44_3.down
theorem row_85_44 : Rows 85 44 45 := single (bind run_85_44_0 (bind run_85_44_1 (bind run_85_44_2 run_85_44_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_82_0 : PLift (cut 86 82 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_82_0 : cut 86 82 0 7 = true := vizMemCalc_run_86_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_82_1 : PLift (rest 86 82 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_82_1 : rest 86 82 7 = true := vizMemCalc_run_86_82_1.down
theorem row_86_82 : Rows 86 82 83 := single (bind run_86_82_0 run_86_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_18_0 : PLift (rest 88 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_18_0 : rest 88 18 0 = true := vizMemCalc_run_88_18_0.down
theorem row_88_18 : Rows 88 18 19 := single run_88_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_80_0 : PLift (cut 88 80 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_80_0 : cut 88 80 0 23 = true := vizMemCalc_run_88_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_80_1 : PLift (rest 88 80 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_80_1 : rest 88 80 23 = true := vizMemCalc_run_88_80_1.down
theorem row_88_80 : Rows 88 80 81 := single (bind run_88_80_0 run_88_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_108_0 : PLift (cut 88 108 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_108_0 : cut 88 108 0 11 = true := vizMemCalc_run_88_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_108_1 : PLift (cut 88 108 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_108_1 : cut 88 108 11 3 = true := vizMemCalc_run_88_108_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_108_2 : PLift (rest 88 108 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_108_2 : rest 88 108 14 = true := vizMemCalc_run_88_108_2.down
theorem row_88_108 : Rows 88 108 109 := single (bind run_88_108_0 (bind run_88_108_1 run_88_108_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_44_0 : PLift (cut 90 44 0 40 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_44_0 : cut 90 44 0 40 = true := vizMemCalc_run_90_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_44_1 : PLift (rest 90 44 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_44_1 : rest 90 44 40 = true := vizMemCalc_run_90_44_1.down
theorem row_90_44 : Rows 90 44 45 := single (bind run_90_44_0 run_90_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_92_13 : PLift (many 92 13 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_92_13 : many 92 13 4 = true := vizMemCalc_run_92_13.down
theorem row_92_13 : Rows 92 13 17 := block run_92_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_3 : PLift (many 97 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_3 : many 97 3 2 = true := vizMemCalc_run_97_3.down
theorem row_97_3 : Rows 97 3 5 := block run_97_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_60_0 : PLift (cut 97 60 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_60_0 : cut 97 60 0 20 = true := vizMemCalc_run_97_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_60_1 : PLift (cut 97 60 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_60_1 : cut 97 60 20 3 = true := vizMemCalc_run_97_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_60_2 : PLift (rest 97 60 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_60_2 : rest 97 60 23 = true := vizMemCalc_run_97_60_2.down
theorem row_97_60 : Rows 97 60 61 := single (bind run_97_60_0 (bind run_97_60_1 run_97_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_33_0 : PLift (cut 98 33 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_33_0 : cut 98 33 0 23 = true := vizMemCalc_run_98_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_33_1 : PLift (cut 98 33 23 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_33_1 : cut 98 33 23 10 = true := vizMemCalc_run_98_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_33_2 : PLift (rest 98 33 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_33_2 : rest 98 33 33 = true := vizMemCalc_run_98_33_2.down
theorem row_98_33 : Rows 98 33 34 := single (bind run_98_33_0 (bind run_98_33_1 run_98_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_54_0 : PLift (cut 98 54 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_54_0 : cut 98 54 0 11 = true := vizMemCalc_run_98_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_54_1 : PLift (cut 98 54 11 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_54_1 : cut 98 54 11 13 = true := vizMemCalc_run_98_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_54_2 : PLift (rest 98 54 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_54_2 : rest 98 54 24 = true := vizMemCalc_run_98_54_2.down
theorem row_98_54 : Rows 98 54 55 := single (bind run_98_54_0 (bind run_98_54_1 run_98_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_43_0 : PLift (rest 100 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_43_0 : rest 100 43 0 = true := vizMemCalc_run_100_43_0.down
theorem row_100_43 : Rows 100 43 44 := single run_100_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_22_0 : PLift (rest 101 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_22_0 : rest 101 22 0 = true := vizMemCalc_run_101_22_0.down
theorem row_101_22 : Rows 101 22 23 := single run_101_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_30_0 : PLift (cut 103 30 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_30_0 : cut 103 30 0 20 = true := vizMemCalc_run_103_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_30_1 : PLift (rest 103 30 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_30_1 : rest 103 30 20 = true := vizMemCalc_run_103_30_1.down
theorem row_103_30 : Rows 103 30 31 := single (bind run_103_30_0 run_103_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_78_0 : PLift (rest 103 78 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_78_0 : rest 103 78 0 = true := vizMemCalc_run_103_78_0.down
theorem row_103_78 : Rows 103 78 79 := single run_103_78_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_7_0 : PLift (cut 105 7 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_7_0 : cut 105 7 0 23 = true := vizMemCalc_run_105_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_7_1 : PLift (rest 105 7 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_7_1 : rest 105 7 23 = true := vizMemCalc_run_105_7_1.down
theorem row_105_7 : Rows 105 7 8 := single (bind run_105_7_0 run_105_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_36_0 : PLift (cut 105 36 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_36_0 : cut 105 36 0 11 = true := vizMemCalc_run_105_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_36_1 : PLift (cut 105 36 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_36_1 : cut 105 36 11 9 = true := vizMemCalc_run_105_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_36_2 : PLift (cut 105 36 20 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_36_2 : cut 105 36 20 20 = true := vizMemCalc_run_105_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_36_3 : PLift (rest 105 36 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_36_3 : rest 105 36 40 = true := vizMemCalc_run_105_36_3.down
theorem row_105_36 : Rows 105 36 37 := single (bind run_105_36_0 (bind run_105_36_1 (bind run_105_36_2 run_105_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_71_0 : PLift (cut 105 71 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_71_0 : cut 105 71 0 12 = true := vizMemCalc_run_105_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_71_1 : PLift (rest 105 71 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_71_1 : rest 105 71 12 = true := vizMemCalc_run_105_71_1.down
theorem row_105_71 : Rows 105 71 72 := single (bind run_105_71_0 run_105_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_79_0 : PLift (rest 105 79 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_79_0 : rest 105 79 0 = true := vizMemCalc_run_105_79_0.down
theorem row_105_79 : Rows 105 79 80 := single run_105_79_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_0 : PLift (cut 119 50 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_50_0 : cut 119 50 0 12 = true := vizMemCalc_run_119_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_1 : PLift (cut 119 50 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_50_1 : cut 119 50 12 8 = true := vizMemCalc_run_119_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_2 : PLift (cut 119 50 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_50_2 : cut 119 50 20 2 = true := vizMemCalc_run_119_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_3 : PLift (cut 119 50 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_50_3 : cut 119 50 22 3 = true := vizMemCalc_run_119_50_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_4 : PLift (cut 119 50 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_50_4 : cut 119 50 25 4 = true := vizMemCalc_run_119_50_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_5 : PLift (cut 119 50 29 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_50_5 : cut 119 50 29 9 = true := vizMemCalc_run_119_50_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_6 : PLift (cut 119 50 38 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_50_6 : cut 119 50 38 1 = true := vizMemCalc_run_119_50_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_50_7 : PLift (rest 119 50 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_50_7 : rest 119 50 39 = true := vizMemCalc_run_119_50_7.down
theorem row_119_50 : Rows 119 50 51 := single (bind run_119_50_0 (bind run_119_50_1 (bind run_119_50_2 (bind run_119_50_3 (bind run_119_50_4 (bind run_119_50_5 (bind run_119_50_6 run_119_50_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_58_0 : PLift (cut 119 58 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_58_0 : cut 119 58 0 18 = true := vizMemCalc_run_119_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_58_1 : PLift (cut 119 58 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_58_1 : cut 119 58 18 6 = true := vizMemCalc_run_119_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_58_2 : PLift (cut 119 58 24 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_58_2 : cut 119 58 24 8 = true := vizMemCalc_run_119_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_58_3 : PLift (rest 119 58 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_58_3 : rest 119 58 32 = true := vizMemCalc_run_119_58_3.down
theorem row_119_58 : Rows 119 58 59 := single (bind run_119_58_0 (bind run_119_58_1 (bind run_119_58_2 run_119_58_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_101_0 : PLift (rest 119 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_101_0 : rest 119 101 0 = true := vizMemCalc_run_119_101_0.down
theorem row_119_101 : Rows 119 101 102 := single run_119_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_41_0 : PLift (cut 122 41 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_41_0 : cut 122 41 0 8 = true := vizMemCalc_run_122_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_41_1 : PLift (cut 122 41 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_41_1 : cut 122 41 8 1 = true := vizMemCalc_run_122_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_41_2 : PLift (rest 122 41 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_41_2 : rest 122 41 9 = true := vizMemCalc_run_122_41_2.down
theorem row_122_41 : Rows 122 41 42 := single (bind run_122_41_0 (bind run_122_41_1 run_122_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_70 : PLift (many 122 70 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_70 : many 122 70 3 = true := vizMemCalc_run_122_70.down
theorem row_122_70 : Rows 122 70 73 := block run_122_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_16_0 : PLift (rest 125 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_16_0 : rest 125 16 0 = true := vizMemCalc_run_125_16_0.down
theorem row_125_16 : Rows 125 16 17 := single run_125_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_86_0 : PLift (cut 125 86 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_86_0 : cut 125 86 0 14 = true := vizMemCalc_run_125_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_86_1 : PLift (rest 125 86 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_86_1 : rest 125 86 14 = true := vizMemCalc_run_125_86_1.down
theorem row_125_86 : Rows 125 86 87 := single (bind run_125_86_0 run_125_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_104_0 : PLift (cut 125 104 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_104_0 : cut 125 104 0 9 = true := vizMemCalc_run_125_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_104_1 : PLift (rest 125 104 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_104_1 : rest 125 104 9 = true := vizMemCalc_run_125_104_1.down
theorem row_125_104 : Rows 125 104 105 := single (bind run_125_104_0 run_125_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_47_0 : PLift (rest 127 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_47_0 : rest 127 47 0 = true := vizMemCalc_run_127_47_0.down
theorem row_127_47 : Rows 127 47 48 := single run_127_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_46_0 : PLift (rest 128 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_46_0 : rest 128 46 0 = true := vizMemCalc_run_128_46_0.down
theorem row_128_46 : Rows 128 46 47 := single run_128_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_74_0 : PLift (rest 128 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_74_0 : rest 128 74 0 = true := vizMemCalc_run_128_74_0.down
theorem row_128_74 : Rows 128 74 75 := single run_128_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_12_0 : PLift (cut 129 12 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_12_0 : cut 129 12 0 27 = true := vizMemCalc_run_129_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_12_1 : PLift (rest 129 12 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_12_1 : rest 129 12 27 = true := vizMemCalc_run_129_12_1.down
theorem row_129_12 : Rows 129 12 13 := single (bind run_129_12_0 run_129_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_58_0 : PLift (cut 129 58 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_58_0 : cut 129 58 0 7 = true := vizMemCalc_run_129_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_58_1 : PLift (cut 129 58 7 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_58_1 : cut 129 58 7 9 = true := vizMemCalc_run_129_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_58_2 : PLift (cut 129 58 16 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_58_2 : cut 129 58 16 13 = true := vizMemCalc_run_129_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_58_3 : PLift (cut 129 58 29 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_58_3 : cut 129 58 29 6 = true := vizMemCalc_run_129_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_58_4 : PLift (cut 129 58 35 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_58_4 : cut 129 58 35 4 = true := vizMemCalc_run_129_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_58_5 : PLift (rest 129 58 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_58_5 : rest 129 58 39 = true := vizMemCalc_run_129_58_5.down
theorem row_129_58 : Rows 129 58 59 := single (bind run_129_58_0 (bind run_129_58_1 (bind run_129_58_2 (bind run_129_58_3 (bind run_129_58_4 run_129_58_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_64_0 : PLift (cut 129 64 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_64_0 : cut 129 64 0 12 = true := vizMemCalc_run_129_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_64_1 : PLift (rest 129 64 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_64_1 : rest 129 64 12 = true := vizMemCalc_run_129_64_1.down
theorem row_129_64 : Rows 129 64 65 := single (bind run_129_64_0 run_129_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_8_0 : PLift (rest 130 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_8_0 : rest 130 8 0 = true := vizMemCalc_run_130_8_0.down
theorem row_130_8 : Rows 130 8 9 := single run_130_8_0


end KTen.SupportBatch
