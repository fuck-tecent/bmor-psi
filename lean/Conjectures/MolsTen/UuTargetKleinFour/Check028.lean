import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_23_0 : PLift (cut 19 23 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_19_23_0 : cut 19 23 0 8 = true := vizMemCalc_run_19_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_23_1 : PLift (rest 19 23 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_19_23_1 : rest 19 23 8 = true := vizMemCalc_run_19_23_1.down
theorem row_19_23 : Rows 19 23 24 := single (bind run_19_23_0 run_19_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_0 : PLift (many 26 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_0 : many 26 0 3 = true := vizMemCalc_run_26_0.down
theorem row_26_0 : Rows 26 0 3 := block run_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_32_0 : PLift (cut 26 32 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_32_0 : cut 26 32 0 21 = true := vizMemCalc_run_26_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_32_1 : PLift (rest 26 32 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_32_1 : rest 26 32 21 = true := vizMemCalc_run_26_32_1.down
theorem row_26_32 : Rows 26 32 33 := single (bind run_26_32_0 run_26_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_35_2_0 : PLift (cut 35 2 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_35_2_0 : cut 35 2 0 9 = true := vizMemCalc_run_35_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_35_2_1 : PLift (rest 35 2 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_35_2_1 : rest 35 2 9 = true := vizMemCalc_run_35_2_1.down
theorem row_35_2 : Rows 35 2 3 := single (bind run_35_2_0 run_35_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_51_0 : PLift (rest 37 51 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_51_0 : rest 37 51 0 = true := vizMemCalc_run_37_51_0.down
theorem row_37_51 : Rows 37 51 52 := single run_37_51_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_3 : PLift (many 40 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_40_3 : many 40 3 2 = true := vizMemCalc_run_40_3.down
theorem row_40_3 : Rows 40 3 5 := block run_40_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_8_0 : PLift (rest 45 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_8_0 : rest 45 8 0 = true := vizMemCalc_run_45_8_0.down
theorem row_45_8 : Rows 45 8 9 := single run_45_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_21_0 : PLift (cut 45 21 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_21_0 : cut 45 21 0 24 = true := vizMemCalc_run_45_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_21_1 : PLift (rest 45 21 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_21_1 : rest 45 21 24 = true := vizMemCalc_run_45_21_1.down
theorem row_45_21 : Rows 45 21 22 := single (bind run_45_21_0 run_45_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_60_0 : PLift (cut 45 60 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_60_0 : cut 45 60 0 14 = true := vizMemCalc_run_45_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_60_1 : PLift (rest 45 60 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_60_1 : rest 45 60 14 = true := vizMemCalc_run_45_60_1.down
theorem row_45_60 : Rows 45 60 61 := single (bind run_45_60_0 run_45_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_78_0 : PLift (cut 47 78 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_78_0 : cut 47 78 0 7 = true := vizMemCalc_run_47_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_78_1 : PLift (cut 47 78 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_78_1 : cut 47 78 7 5 = true := vizMemCalc_run_47_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_78_2 : PLift (cut 47 78 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_78_2 : cut 47 78 12 5 = true := vizMemCalc_run_47_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_78_3 : PLift (rest 47 78 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_78_3 : rest 47 78 17 = true := vizMemCalc_run_47_78_3.down
theorem row_47_78 : Rows 47 78 79 := single (bind run_47_78_0 (bind run_47_78_1 (bind run_47_78_2 run_47_78_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_102 : PLift (many 47 102 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_102 : many 47 102 2 = true := vizMemCalc_run_47_102.down
theorem row_47_102 : Rows 47 102 104 := block run_47_102

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_2_0 : PLift (rest 49 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_2_0 : rest 49 2 0 = true := vizMemCalc_run_49_2_0.down
theorem row_49_2 : Rows 49 2 3 := single run_49_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_6_0 : PLift (rest 49 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_6_0 : rest 49 6 0 = true := vizMemCalc_run_49_6_0.down
theorem row_49_6 : Rows 49 6 7 := single run_49_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_66_0 : PLift (cut 49 66 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_66_0 : cut 49 66 0 15 = true := vizMemCalc_run_49_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_66_1 : PLift (rest 49 66 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_66_1 : rest 49 66 15 = true := vizMemCalc_run_49_66_1.down
theorem row_49_66 : Rows 49 66 67 := single (bind run_49_66_0 run_49_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_66_0 : PLift (rest 51 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_66_0 : rest 51 66 0 = true := vizMemCalc_run_51_66_0.down
theorem row_51_66 : Rows 51 66 67 := single run_51_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_4_0 : PLift (cut 52 4 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_4_0 : cut 52 4 0 15 = true := vizMemCalc_run_52_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_4_1 : PLift (cut 52 4 15 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_4_1 : cut 52 4 15 19 = true := vizMemCalc_run_52_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_4_2 : PLift (rest 52 4 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_4_2 : rest 52 4 34 = true := vizMemCalc_run_52_4_2.down
theorem row_52_4 : Rows 52 4 5 := single (bind run_52_4_0 (bind run_52_4_1 run_52_4_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_94_0 : PLift (cut 52 94 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_94_0 : cut 52 94 0 8 = true := vizMemCalc_run_52_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_94_1 : PLift (cut 52 94 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_94_1 : cut 52 94 8 5 = true := vizMemCalc_run_52_94_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_94_2 : PLift (cut 52 94 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_94_2 : cut 52 94 13 6 = true := vizMemCalc_run_52_94_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_94_3 : PLift (cut 52 94 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_94_3 : cut 52 94 19 6 = true := vizMemCalc_run_52_94_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_94_4 : PLift (cut 52 94 25 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_94_4 : cut 52 94 25 2 = true := vizMemCalc_run_52_94_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_94_5 : PLift (rest 52 94 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_94_5 : rest 52 94 27 = true := vizMemCalc_run_52_94_5.down
theorem row_52_94 : Rows 52 94 95 := single (bind run_52_94_0 (bind run_52_94_1 (bind run_52_94_2 (bind run_52_94_3 (bind run_52_94_4 run_52_94_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_16_0 : PLift (rest 54 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_16_0 : rest 54 16 0 = true := vizMemCalc_run_54_16_0.down
theorem row_54_16 : Rows 54 16 17 := single run_54_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_30_0 : PLift (cut 54 30 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_30_0 : cut 54 30 0 8 = true := vizMemCalc_run_54_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_30_1 : PLift (cut 54 30 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_30_1 : cut 54 30 8 7 = true := vizMemCalc_run_54_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_30_2 : PLift (cut 54 30 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_30_2 : cut 54 30 15 6 = true := vizMemCalc_run_54_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_30_3 : PLift (cut 54 30 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_30_3 : cut 54 30 21 6 = true := vizMemCalc_run_54_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_30_4 : PLift (rest 54 30 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_30_4 : rest 54 30 27 = true := vizMemCalc_run_54_30_4.down
theorem row_54_30 : Rows 54 30 31 := single (bind run_54_30_0 (bind run_54_30_1 (bind run_54_30_2 (bind run_54_30_3 run_54_30_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_32_0 : PLift (cut 55 32 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_32_0 : cut 55 32 0 13 = true := vizMemCalc_run_55_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_32_1 : PLift (cut 55 32 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_32_1 : cut 55 32 13 5 = true := vizMemCalc_run_55_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_32_2 : PLift (cut 55 32 18 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_32_2 : cut 55 32 18 9 = true := vizMemCalc_run_55_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_32_3 : PLift (cut 55 32 27 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_32_3 : cut 55 32 27 5 = true := vizMemCalc_run_55_32_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_32_4 : PLift (rest 55 32 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_32_4 : rest 55 32 32 = true := vizMemCalc_run_55_32_4.down
theorem row_55_32 : Rows 55 32 33 := single (bind run_55_32_0 (bind run_55_32_1 (bind run_55_32_2 (bind run_55_32_3 run_55_32_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_87_0 : PLift (rest 55 87 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_87_0 : rest 55 87 0 = true := vizMemCalc_run_55_87_0.down
theorem row_55_87 : Rows 55 87 88 := single run_55_87_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_90_0 : PLift (cut 58 90 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_90_0 : cut 58 90 0 11 = true := vizMemCalc_run_58_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_90_1 : PLift (rest 58 90 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_90_1 : rest 58 90 11 = true := vizMemCalc_run_58_90_1.down
theorem row_58_90 : Rows 58 90 91 := single (bind run_58_90_0 run_58_90_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_7_0 : PLift (cut 59 7 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_7_0 : cut 59 7 0 23 = true := vizMemCalc_run_59_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_7_1 : PLift (cut 59 7 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_7_1 : cut 59 7 23 6 = true := vizMemCalc_run_59_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_7_2 : PLift (rest 59 7 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_7_2 : rest 59 7 29 = true := vizMemCalc_run_59_7_2.down
theorem row_59_7 : Rows 59 7 8 := single (bind run_59_7_0 (bind run_59_7_1 run_59_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_13_0 : PLift (cut 59 13 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_13_0 : cut 59 13 0 29 = true := vizMemCalc_run_59_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_13_1 : PLift (rest 59 13 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_13_1 : rest 59 13 29 = true := vizMemCalc_run_59_13_1.down
theorem row_59_13 : Rows 59 13 14 := single (bind run_59_13_0 run_59_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_48_0 : PLift (cut 67 48 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_48_0 : cut 67 48 0 8 = true := vizMemCalc_run_67_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_48_1 : PLift (cut 67 48 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_48_1 : cut 67 48 8 4 = true := vizMemCalc_run_67_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_48_2 : PLift (rest 67 48 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_48_2 : rest 67 48 12 = true := vizMemCalc_run_67_48_2.down
theorem row_67_48 : Rows 67 48 49 := single (bind run_67_48_0 (bind run_67_48_1 run_67_48_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_29_0 : PLift (cut 70 29 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_29_0 : cut 70 29 0 16 = true := vizMemCalc_run_70_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_29_1 : PLift (cut 70 29 16 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_29_1 : cut 70 29 16 15 = true := vizMemCalc_run_70_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_29_2 : PLift (rest 70 29 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_29_2 : rest 70 29 31 = true := vizMemCalc_run_70_29_2.down
theorem row_70_29 : Rows 70 29 30 := single (bind run_70_29_0 (bind run_70_29_1 run_70_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_38_0 : PLift (cut 70 38 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_38_0 : cut 70 38 0 12 = true := vizMemCalc_run_70_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_38_1 : PLift (cut 70 38 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_38_1 : cut 70 38 12 11 = true := vizMemCalc_run_70_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_38_2 : PLift (rest 70 38 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_38_2 : rest 70 38 23 = true := vizMemCalc_run_70_38_2.down
theorem row_70_38 : Rows 70 38 39 := single (bind run_70_38_0 (bind run_70_38_1 run_70_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_108_0 : PLift (rest 71 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_108_0 : rest 71 108 0 = true := vizMemCalc_run_71_108_0.down
theorem row_71_108 : Rows 71 108 109 := single run_71_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_7_0 : PLift (cut 72 7 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_7_0 : cut 72 7 0 12 = true := vizMemCalc_run_72_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_7_1 : PLift (rest 72 7 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_7_1 : rest 72 7 12 = true := vizMemCalc_run_72_7_1.down
theorem row_72_7 : Rows 72 7 8 := single (bind run_72_7_0 run_72_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_105 : PLift (many 72 105 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_105 : many 72 105 3 = true := vizMemCalc_run_72_105.down
theorem row_72_105 : Rows 72 105 108 := block run_72_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_2_0 : PLift (rest 73 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_2_0 : rest 73 2 0 = true := vizMemCalc_run_73_2_0.down
theorem row_73_2 : Rows 73 2 3 := single run_73_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_17_0 : PLift (cut 74 17 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_17_0 : cut 74 17 0 13 = true := vizMemCalc_run_74_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_17_1 : PLift (rest 74 17 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_17_1 : rest 74 17 13 = true := vizMemCalc_run_74_17_1.down
theorem row_74_17 : Rows 74 17 18 := single (bind run_74_17_0 run_74_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_38_0 : PLift (cut 74 38 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_38_0 : cut 74 38 0 17 = true := vizMemCalc_run_74_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_38_1 : PLift (cut 74 38 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_38_1 : cut 74 38 17 10 = true := vizMemCalc_run_74_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_38_2 : PLift (cut 74 38 27 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_38_2 : cut 74 38 27 14 = true := vizMemCalc_run_74_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_38_3 : PLift (rest 74 38 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_38_3 : rest 74 38 41 = true := vizMemCalc_run_74_38_3.down
theorem row_74_38 : Rows 74 38 39 := single (bind run_74_38_0 (bind run_74_38_1 (bind run_74_38_2 run_74_38_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_45_0 : PLift (cut 74 45 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_45_0 : cut 74 45 0 24 = true := vizMemCalc_run_74_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_45_1 : PLift (cut 74 45 24 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_45_1 : cut 74 45 24 13 = true := vizMemCalc_run_74_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_45_2 : PLift (rest 74 45 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_45_2 : rest 74 45 37 = true := vizMemCalc_run_74_45_2.down
theorem row_74_45 : Rows 74 45 46 := single (bind run_74_45_0 (bind run_74_45_1 run_74_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_16_0 : PLift (cut 76 16 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_16_0 : cut 76 16 0 11 = true := vizMemCalc_run_76_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_16_1 : PLift (cut 76 16 11 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_16_1 : cut 76 16 11 12 = true := vizMemCalc_run_76_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_16_2 : PLift (rest 76 16 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_16_2 : rest 76 16 23 = true := vizMemCalc_run_76_16_2.down
theorem row_76_16 : Rows 76 16 17 := single (bind run_76_16_0 (bind run_76_16_1 run_76_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_135_0 : PLift (rest 76 135 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_135_0 : rest 76 135 0 = true := vizMemCalc_run_76_135_0.down
theorem row_76_135 : Rows 76 135 136 := single run_76_135_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_104_0 : PLift (cut 80 104 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_104_0 : cut 80 104 0 8 = true := vizMemCalc_run_80_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_104_1 : PLift (rest 80 104 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_104_1 : rest 80 104 8 = true := vizMemCalc_run_80_104_1.down
theorem row_80_104 : Rows 80 104 105 := single (bind run_80_104_0 run_80_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_37_0 : PLift (cut 81 37 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_37_0 : cut 81 37 0 29 = true := vizMemCalc_run_81_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_37_1 : PLift (rest 81 37 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_37_1 : rest 81 37 29 = true := vizMemCalc_run_81_37_1.down
theorem row_81_37 : Rows 81 37 38 := single (bind run_81_37_0 run_81_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_41_0 : PLift (rest 81 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_41_0 : rest 81 41 0 = true := vizMemCalc_run_81_41_0.down
theorem row_81_41 : Rows 81 41 42 := single run_81_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_62_0 : PLift (cut 82 62 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_62_0 : cut 82 62 0 22 = true := vizMemCalc_run_82_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_62_1 : PLift (cut 82 62 22 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_62_1 : cut 82 62 22 15 = true := vizMemCalc_run_82_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_62_2 : PLift (rest 82 62 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_62_2 : rest 82 62 37 = true := vizMemCalc_run_82_62_2.down
theorem row_82_62 : Rows 82 62 63 := single (bind run_82_62_0 (bind run_82_62_1 run_82_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_64_0 : PLift (rest 84 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_64_0 : rest 84 64 0 = true := vizMemCalc_run_84_64_0.down
theorem row_84_64 : Rows 84 64 65 := single run_84_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_27_0 : PLift (rest 86 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_27_0 : rest 86 27 0 = true := vizMemCalc_run_86_27_0.down
theorem row_86_27 : Rows 86 27 28 := single run_86_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_66 : PLift (many 87 66 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_87_66 : many 87 66 2 = true := vizMemCalc_run_87_66.down
theorem row_87_66 : Rows 87 66 68 := block run_87_66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_6_0 : PLift (cut 88 6 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_6_0 : cut 88 6 0 13 = true := vizMemCalc_run_88_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_6_1 : PLift (cut 88 6 13 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_6_1 : cut 88 6 13 2 = true := vizMemCalc_run_88_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_6_2 : PLift (cut 88 6 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_6_2 : cut 88 6 15 5 = true := vizMemCalc_run_88_6_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_6_3 : PLift (rest 88 6 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_6_3 : rest 88 6 20 = true := vizMemCalc_run_88_6_3.down
theorem row_88_6 : Rows 88 6 7 := single (bind run_88_6_0 (bind run_88_6_1 (bind run_88_6_2 run_88_6_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_112_0 : PLift (cut 90 112 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_112_0 : cut 90 112 0 13 = true := vizMemCalc_run_90_112_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_112_1 : PLift (rest 90 112 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_112_1 : rest 90 112 13 = true := vizMemCalc_run_90_112_1.down
theorem row_90_112 : Rows 90 112 113 := single (bind run_90_112_0 run_90_112_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_123_0 : PLift (cut 90 123 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_123_0 : cut 90 123 0 10 = true := vizMemCalc_run_90_123_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_123_1 : PLift (rest 90 123 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_123_1 : rest 90 123 10 = true := vizMemCalc_run_90_123_1.down
theorem row_90_123 : Rows 90 123 124 := single (bind run_90_123_0 run_90_123_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_38_0 : PLift (cut 97 38 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_38_0 : cut 97 38 0 8 = true := vizMemCalc_run_97_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_38_1 : PLift (cut 97 38 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_38_1 : cut 97 38 8 9 = true := vizMemCalc_run_97_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_38_2 : PLift (cut 97 38 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_38_2 : cut 97 38 17 2 = true := vizMemCalc_run_97_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_38_3 : PLift (cut 97 38 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_38_3 : cut 97 38 19 5 = true := vizMemCalc_run_97_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_38_4 : PLift (cut 97 38 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_38_4 : cut 97 38 24 5 = true := vizMemCalc_run_97_38_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_38_5 : PLift (rest 97 38 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_38_5 : rest 97 38 29 = true := vizMemCalc_run_97_38_5.down
theorem row_97_38 : Rows 97 38 39 := single (bind run_97_38_0 (bind run_97_38_1 (bind run_97_38_2 (bind run_97_38_3 (bind run_97_38_4 run_97_38_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_9_0 : PLift (cut 101 9 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_9_0 : cut 101 9 0 7 = true := vizMemCalc_run_101_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_9_1 : PLift (cut 101 9 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_9_1 : cut 101 9 7 4 = true := vizMemCalc_run_101_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_9_2 : PLift (rest 101 9 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_9_2 : rest 101 9 11 = true := vizMemCalc_run_101_9_2.down
theorem row_101_9 : Rows 101 9 10 := single (bind run_101_9_0 (bind run_101_9_1 run_101_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_23_0 : PLift (cut 101 23 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_23_0 : cut 101 23 0 32 = true := vizMemCalc_run_101_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_23_1 : PLift (rest 101 23 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_23_1 : rest 101 23 32 = true := vizMemCalc_run_101_23_1.down
theorem row_101_23 : Rows 101 23 24 := single (bind run_101_23_0 run_101_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_41_0 : PLift (cut 101 41 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_41_0 : cut 101 41 0 15 = true := vizMemCalc_run_101_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_41_1 : PLift (cut 101 41 15 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_41_1 : cut 101 41 15 16 = true := vizMemCalc_run_101_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_41_2 : PLift (rest 101 41 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_41_2 : rest 101 41 31 = true := vizMemCalc_run_101_41_2.down
theorem row_101_41 : Rows 101 41 42 := single (bind run_101_41_0 (bind run_101_41_1 run_101_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_57_0 : PLift (cut 101 57 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_57_0 : cut 101 57 0 22 = true := vizMemCalc_run_101_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_57_1 : PLift (rest 101 57 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_57_1 : rest 101 57 22 = true := vizMemCalc_run_101_57_1.down
theorem row_101_57 : Rows 101 57 58 := single (bind run_101_57_0 run_101_57_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_84_0 : PLift (rest 101 84 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_84_0 : rest 101 84 0 = true := vizMemCalc_run_101_84_0.down
theorem row_101_84 : Rows 101 84 85 := single run_101_84_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_54_0 : PLift (cut 102 54 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_54_0 : cut 102 54 0 15 = true := vizMemCalc_run_102_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_54_1 : PLift (cut 102 54 15 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_54_1 : cut 102 54 15 15 = true := vizMemCalc_run_102_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_54_2 : PLift (rest 102 54 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_54_2 : rest 102 54 30 = true := vizMemCalc_run_102_54_2.down
theorem row_102_54 : Rows 102 54 55 := single (bind run_102_54_0 (bind run_102_54_1 run_102_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_60_0 : PLift (cut 102 60 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_60_0 : cut 102 60 0 35 = true := vizMemCalc_run_102_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_60_1 : PLift (rest 102 60 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_60_1 : rest 102 60 35 = true := vizMemCalc_run_102_60_1.down
theorem row_102_60 : Rows 102 60 61 := single (bind run_102_60_0 run_102_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_74_0 : PLift (cut 102 74 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_74_0 : cut 102 74 0 4 = true := vizMemCalc_run_102_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_74_1 : PLift (cut 102 74 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_74_1 : cut 102 74 4 5 = true := vizMemCalc_run_102_74_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_74_2 : PLift (rest 102 74 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_74_2 : rest 102 74 9 = true := vizMemCalc_run_102_74_2.down
theorem row_102_74 : Rows 102 74 75 := single (bind run_102_74_0 (bind run_102_74_1 run_102_74_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_78_0 : PLift (cut 102 78 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_78_0 : cut 102 78 0 9 = true := vizMemCalc_run_102_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_78_1 : PLift (rest 102 78 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_78_1 : rest 102 78 9 = true := vizMemCalc_run_102_78_1.down
theorem row_102_78 : Rows 102 78 79 := single (bind run_102_78_0 run_102_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_97_0 : PLift (cut 102 97 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_97_0 : cut 102 97 0 8 = true := vizMemCalc_run_102_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_97_1 : PLift (rest 102 97 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_97_1 : rest 102 97 8 = true := vizMemCalc_run_102_97_1.down
theorem row_102_97 : Rows 102 97 98 := single (bind run_102_97_0 run_102_97_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_107_0 : PLift (rest 102 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_107_0 : rest 102 107 0 = true := vizMemCalc_run_102_107_0.down
theorem row_102_107 : Rows 102 107 108 := single run_102_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_99_0 : PLift (cut 103 99 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_99_0 : cut 103 99 0 10 = true := vizMemCalc_run_103_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_99_1 : PLift (rest 103 99 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_99_1 : rest 103 99 10 = true := vizMemCalc_run_103_99_1.down
theorem row_103_99 : Rows 103 99 100 := single (bind run_103_99_0 run_103_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_23 : PLift (many 104 23 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_104_23 : many 104 23 3 = true := vizMemCalc_run_104_23.down
theorem row_104_23 : Rows 104 23 26 := block run_104_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_34_0 : PLift (cut 105 34 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_34_0 : cut 105 34 0 15 = true := vizMemCalc_run_105_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_34_1 : PLift (cut 105 34 15 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_34_1 : cut 105 34 15 1 = true := vizMemCalc_run_105_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_34_2 : PLift (cut 105 34 16 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_34_2 : cut 105 34 16 9 = true := vizMemCalc_run_105_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_34_3 : PLift (cut 105 34 25 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_34_3 : cut 105 34 25 18 = true := vizMemCalc_run_105_34_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_34_4 : PLift (rest 105 34 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_34_4 : rest 105 34 43 = true := vizMemCalc_run_105_34_4.down
theorem row_105_34 : Rows 105 34 35 := single (bind run_105_34_0 (bind run_105_34_1 (bind run_105_34_2 (bind run_105_34_3 run_105_34_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_65_0 : PLift (cut 105 65 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_65_0 : cut 105 65 0 13 = true := vizMemCalc_run_105_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_65_1 : PLift (rest 105 65 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_65_1 : rest 105 65 13 = true := vizMemCalc_run_105_65_1.down
theorem row_105_65 : Rows 105 65 66 := single (bind run_105_65_0 run_105_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_43 : PLift (many 107 43 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_43 : many 107 43 3 = true := vizMemCalc_run_107_43.down
theorem row_107_43 : Rows 107 43 46 := block run_107_43

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_12 : PLift (many 109 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_12 : many 109 12 2 = true := vizMemCalc_run_109_12.down
theorem row_109_12 : Rows 109 12 14 := block run_109_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_32_0 : PLift (rest 109 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_32_0 : rest 109 32 0 = true := vizMemCalc_run_109_32_0.down
theorem row_109_32 : Rows 109 32 33 := single run_109_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_24 : PLift (many 113 24 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_24 : many 113 24 3 = true := vizMemCalc_run_113_24.down
theorem row_113_24 : Rows 113 24 27 := block run_113_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_11_0 : PLift (cut 118 11 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_11_0 : cut 118 11 0 7 = true := vizMemCalc_run_118_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_11_1 : PLift (cut 118 11 7 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_11_1 : cut 118 11 7 11 = true := vizMemCalc_run_118_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_11_2 : PLift (cut 118 11 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_11_2 : cut 118 11 18 6 = true := vizMemCalc_run_118_11_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_11_3 : PLift (rest 118 11 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_11_3 : rest 118 11 24 = true := vizMemCalc_run_118_11_3.down
theorem row_118_11 : Rows 118 11 12 := single (bind run_118_11_0 (bind run_118_11_1 (bind run_118_11_2 run_118_11_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_17_0 : PLift (rest 118 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_17_0 : rest 118 17 0 = true := vizMemCalc_run_118_17_0.down
theorem row_118_17 : Rows 118 17 18 := single run_118_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_115_0 : PLift (cut 118 115 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_115_0 : cut 118 115 0 6 = true := vizMemCalc_run_118_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_115_1 : PLift (rest 118 115 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_115_1 : rest 118 115 6 = true := vizMemCalc_run_118_115_1.down
theorem row_118_115 : Rows 118 115 116 := single (bind run_118_115_0 run_118_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_84_0 : PLift (cut 119 84 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_84_0 : cut 119 84 0 5 = true := vizMemCalc_run_119_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_84_1 : PLift (cut 119 84 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_84_1 : cut 119 84 5 2 = true := vizMemCalc_run_119_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_84_2 : PLift (cut 119 84 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_84_2 : cut 119 84 7 6 = true := vizMemCalc_run_119_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_84_3 : PLift (rest 119 84 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_84_3 : rest 119 84 13 = true := vizMemCalc_run_119_84_3.down
theorem row_119_84 : Rows 119 84 85 := single (bind run_119_84_0 (bind run_119_84_1 (bind run_119_84_2 run_119_84_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_19 : PLift (many 121 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_19 : many 121 19 2 = true := vizMemCalc_run_121_19.down
theorem row_121_19 : Rows 121 19 21 := block run_121_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_82_0 : PLift (cut 122 82 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_82_0 : cut 122 82 0 11 = true := vizMemCalc_run_122_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_82_1 : PLift (rest 122 82 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_82_1 : rest 122 82 11 = true := vizMemCalc_run_122_82_1.down
theorem row_122_82 : Rows 122 82 83 := single (bind run_122_82_0 run_122_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_88 : PLift (many 122 88 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_88 : many 122 88 11 = true := vizMemCalc_run_122_88.down
theorem row_122_88 : Rows 122 88 99 := block run_122_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_116 : PLift (many 125 116 28 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_125_116 : many 125 116 28 = true := vizMemCalc_run_125_116.down
theorem row_125_116 : Rows 125 116 144 := block run_125_116

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_33_0 : PLift (rest 126 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_33_0 : rest 126 33 0 = true := vizMemCalc_run_126_33_0.down
theorem row_126_33 : Rows 126 33 34 := single run_126_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_97 : PLift (many 127 97 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_97 : many 127 97 2 = true := vizMemCalc_run_127_97.down
theorem row_127_97 : Rows 127 97 99 := block run_127_97

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_0 : PLift (cut 129 48 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_0 : cut 129 48 0 6 = true := vizMemCalc_run_129_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_1 : PLift (cut 129 48 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_1 : cut 129 48 6 3 = true := vizMemCalc_run_129_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_2 : PLift (cut 129 48 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_2 : cut 129 48 9 5 = true := vizMemCalc_run_129_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_3 : PLift (cut 129 48 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_3 : cut 129 48 14 6 = true := vizMemCalc_run_129_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_4 : PLift (cut 129 48 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_4 : cut 129 48 20 3 = true := vizMemCalc_run_129_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_5 : PLift (cut 129 48 23 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_5 : cut 129 48 23 10 = true := vizMemCalc_run_129_48_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_6 : PLift (cut 129 48 33 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_6 : cut 129 48 33 3 = true := vizMemCalc_run_129_48_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_7 : PLift (cut 129 48 36 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_48_7 : cut 129 48 36 3 = true := vizMemCalc_run_129_48_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_48_8 : PLift (rest 129 48 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_48_8 : rest 129 48 39 = true := vizMemCalc_run_129_48_8.down
theorem row_129_48 : Rows 129 48 49 := single (bind run_129_48_0 (bind run_129_48_1 (bind run_129_48_2 (bind run_129_48_3 (bind run_129_48_4 (bind run_129_48_5 (bind run_129_48_6 (bind run_129_48_7 run_129_48_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_78_0 : PLift (cut 129 78 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_78_0 : cut 129 78 0 11 = true := vizMemCalc_run_129_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_78_1 : PLift (rest 129 78 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_78_1 : rest 129 78 11 = true := vizMemCalc_run_129_78_1.down
theorem row_129_78 : Rows 129 78 79 := single (bind run_129_78_0 run_129_78_1)


end KTen.SupportBatch
