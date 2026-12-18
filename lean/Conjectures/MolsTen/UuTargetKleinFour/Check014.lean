import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_5_3 : PLift (many 5 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_5_3 : many 5 3 2 = true := vizMemCalc_run_5_3.down
theorem row_5_3 : Rows 5 3 5 := block run_5_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_12_5 : PLift (many 12 5 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_12_5 : many 12 5 7 = true := vizMemCalc_run_12_5.down
theorem row_12_5 : Rows 12 5 12 := block run_12_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_13_3 : PLift (many 13 3 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_13_3 : many 13 3 6 = true := vizMemCalc_run_13_3.down
theorem row_13_3 : Rows 13 3 9 := block run_13_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_14_8 : PLift (many 14 8 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_14_8 : many 14 8 8 = true := vizMemCalc_run_14_8.down
theorem row_14_8 : Rows 14 8 16 := block run_14_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_24 : PLift (many 19 24 14 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_19_24 : many 19 24 14 = true := vizMemCalc_run_19_24.down
theorem row_19_24 : Rows 19 24 38 := block run_19_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_7 : PLift (many 36 7 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_7 : many 36 7 2 = true := vizMemCalc_run_36_7.down
theorem row_36_7 : Rows 36 7 9 := block run_36_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_32_0 : PLift (cut 37 32 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_32_0 : cut 37 32 0 12 = true := vizMemCalc_run_37_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_32_1 : PLift (cut 37 32 12 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_32_1 : cut 37 32 12 7 = true := vizMemCalc_run_37_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_32_2 : PLift (rest 37 32 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_32_2 : rest 37 32 19 = true := vizMemCalc_run_37_32_2.down
theorem row_37_32 : Rows 37 32 33 := single (bind run_37_32_0 (bind run_37_32_1 run_37_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_6_0 : PLift (cut 38 6 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_38_6_0 : cut 38 6 0 6 = true := vizMemCalc_run_38_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_6_1 : PLift (rest 38 6 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_6_1 : rest 38 6 6 = true := vizMemCalc_run_38_6_1.down
theorem row_38_6 : Rows 38 6 7 := single (bind run_38_6_0 run_38_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_18 : PLift (many 38 18 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_38_18 : many 38 18 8 = true := vizMemCalc_run_38_18.down
theorem row_38_18 : Rows 38 18 26 := block run_38_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_33 : PLift (many 44 33 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_33 : many 44 33 7 = true := vizMemCalc_run_44_33.down
theorem row_44_33 : Rows 44 33 40 := block run_44_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_0 : PLift (many 45 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_0 : many 45 0 2 = true := vizMemCalc_run_45_0.down
theorem row_45_0 : Rows 45 0 2 := block run_45_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_27_0 : PLift (cut 45 27 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_27_0 : cut 45 27 0 17 = true := vizMemCalc_run_45_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_27_1 : PLift (cut 45 27 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_27_1 : cut 45 27 17 1 = true := vizMemCalc_run_45_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_27_2 : PLift (rest 45 27 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_27_2 : rest 45 27 18 = true := vizMemCalc_run_45_27_2.down
theorem row_45_27 : Rows 45 27 28 := single (bind run_45_27_0 (bind run_45_27_1 run_45_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_55_0 : PLift (cut 45 55 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_55_0 : cut 45 55 0 15 = true := vizMemCalc_run_45_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_55_1 : PLift (cut 45 55 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_55_1 : cut 45 55 15 10 = true := vizMemCalc_run_45_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_55_2 : PLift (rest 45 55 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_55_2 : rest 45 55 25 = true := vizMemCalc_run_45_55_2.down
theorem row_45_55 : Rows 45 55 56 := single (bind run_45_55_0 (bind run_45_55_1 run_45_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_29_0 : PLift (cut 46 29 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_29_0 : cut 46 29 0 17 = true := vizMemCalc_run_46_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_29_1 : PLift (cut 46 29 17 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_29_1 : cut 46 29 17 19 = true := vizMemCalc_run_46_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_29_2 : PLift (rest 46 29 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_29_2 : rest 46 29 36 = true := vizMemCalc_run_46_29_2.down
theorem row_46_29 : Rows 46 29 30 := single (bind run_46_29_0 (bind run_46_29_1 run_46_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_31_0 : PLift (cut 46 31 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_31_0 : cut 46 31 0 18 = true := vizMemCalc_run_46_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_31_1 : PLift (rest 46 31 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_31_1 : rest 46 31 18 = true := vizMemCalc_run_46_31_1.down
theorem row_46_31 : Rows 46 31 32 := single (bind run_46_31_0 run_46_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_41_0 : PLift (cut 48 41 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_41_0 : cut 48 41 0 28 = true := vizMemCalc_run_48_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_41_1 : PLift (rest 48 41 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_41_1 : rest 48 41 28 = true := vizMemCalc_run_48_41_1.down
theorem row_48_41 : Rows 48 41 42 := single (bind run_48_41_0 run_48_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_92 : PLift (many 49 92 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_49_92 : many 49 92 2 = true := vizMemCalc_run_49_92.down
theorem row_49_92 : Rows 49 92 94 := block run_49_92

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_98_0 : PLift (cut 50 98 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_98_0 : cut 50 98 0 5 = true := vizMemCalc_run_50_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_98_1 : PLift (rest 50 98 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_98_1 : rest 50 98 5 = true := vizMemCalc_run_50_98_1.down
theorem row_50_98 : Rows 50 98 99 := single (bind run_50_98_0 run_50_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_47_0 : PLift (cut 51 47 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_47_0 : cut 51 47 0 11 = true := vizMemCalc_run_51_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_47_1 : PLift (cut 51 47 11 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_47_1 : cut 51 47 11 10 = true := vizMemCalc_run_51_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_47_2 : PLift (cut 51 47 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_47_2 : cut 51 47 21 3 = true := vizMemCalc_run_51_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_47_3 : PLift (rest 51 47 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_47_3 : rest 51 47 24 = true := vizMemCalc_run_51_47_3.down
theorem row_51_47 : Rows 51 47 48 := single (bind run_51_47_0 (bind run_51_47_1 (bind run_51_47_2 run_51_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_15_0 : PLift (cut 52 15 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_15_0 : cut 52 15 0 15 = true := vizMemCalc_run_52_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_15_1 : PLift (rest 52 15 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_15_1 : rest 52 15 15 = true := vizMemCalc_run_52_15_1.down
theorem row_52_15 : Rows 52 15 16 := single (bind run_52_15_0 run_52_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_69_0 : PLift (cut 52 69 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_69_0 : cut 52 69 0 13 = true := vizMemCalc_run_52_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_69_1 : PLift (rest 52 69 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_69_1 : rest 52 69 13 = true := vizMemCalc_run_52_69_1.down
theorem row_52_69 : Rows 52 69 70 := single (bind run_52_69_0 run_52_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_87_0 : PLift (rest 54 87 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_87_0 : rest 54 87 0 = true := vizMemCalc_run_54_87_0.down
theorem row_54_87 : Rows 54 87 88 := single run_54_87_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_101_0 : PLift (cut 54 101 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_101_0 : cut 54 101 0 8 = true := vizMemCalc_run_54_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_101_1 : PLift (rest 54 101 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_101_1 : rest 54 101 8 = true := vizMemCalc_run_54_101_1.down
theorem row_54_101 : Rows 54 101 102 := single (bind run_54_101_0 run_54_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_10_0 : PLift (rest 55 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_10_0 : rest 55 10 0 = true := vizMemCalc_run_55_10_0.down
theorem row_55_10 : Rows 55 10 11 := single run_55_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_43_0 : PLift (cut 55 43 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_43_0 : cut 55 43 0 15 = true := vizMemCalc_run_55_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_43_1 : PLift (rest 55 43 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_43_1 : rest 55 43 15 = true := vizMemCalc_run_55_43_1.down
theorem row_55_43 : Rows 55 43 44 := single (bind run_55_43_0 run_55_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_101_0 : PLift (rest 55 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_101_0 : rest 55 101 0 = true := vizMemCalc_run_55_101_0.down
theorem row_55_101 : Rows 55 101 102 := single run_55_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_13_0 : PLift (cut 58 13 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_13_0 : cut 58 13 0 10 = true := vizMemCalc_run_58_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_13_1 : PLift (cut 58 13 10 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_13_1 : cut 58 13 10 16 = true := vizMemCalc_run_58_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_13_2 : PLift (rest 58 13 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_13_2 : rest 58 13 26 = true := vizMemCalc_run_58_13_2.down
theorem row_58_13 : Rows 58 13 14 := single (bind run_58_13_0 (bind run_58_13_1 run_58_13_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_47_0 : PLift (cut 58 47 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_47_0 : cut 58 47 0 28 = true := vizMemCalc_run_58_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_47_1 : PLift (cut 58 47 28 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_47_1 : cut 58 47 28 7 = true := vizMemCalc_run_58_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_47_2 : PLift (cut 58 47 35 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_47_2 : cut 58 47 35 2 = true := vizMemCalc_run_58_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_47_3 : PLift (rest 58 47 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_47_3 : rest 58 47 37 = true := vizMemCalc_run_58_47_3.down
theorem row_58_47 : Rows 58 47 48 := single (bind run_58_47_0 (bind run_58_47_1 (bind run_58_47_2 run_58_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_94_0 : PLift (cut 58 94 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_94_0 : cut 58 94 0 7 = true := vizMemCalc_run_58_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_94_1 : PLift (rest 58 94 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_94_1 : rest 58 94 7 = true := vizMemCalc_run_58_94_1.down
theorem row_58_94 : Rows 58 94 95 := single (bind run_58_94_0 run_58_94_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_23_0 : PLift (cut 59 23 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_23_0 : cut 59 23 0 39 = true := vizMemCalc_run_59_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_23_1 : PLift (rest 59 23 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_23_1 : rest 59 23 39 = true := vizMemCalc_run_59_23_1.down
theorem row_59_23 : Rows 59 23 24 := single (bind run_59_23_0 run_59_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_32_0 : PLift (cut 59 32 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_32_0 : cut 59 32 0 12 = true := vizMemCalc_run_59_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_32_1 : PLift (cut 59 32 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_32_1 : cut 59 32 12 10 = true := vizMemCalc_run_59_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_32_2 : PLift (cut 59 32 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_32_2 : cut 59 32 22 10 = true := vizMemCalc_run_59_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_32_3 : PLift (cut 59 32 32 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_32_3 : cut 59 32 32 7 = true := vizMemCalc_run_59_32_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_32_4 : PLift (rest 59 32 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_32_4 : rest 59 32 39 = true := vizMemCalc_run_59_32_4.down
theorem row_59_32 : Rows 59 32 33 := single (bind run_59_32_0 (bind run_59_32_1 (bind run_59_32_2 (bind run_59_32_3 run_59_32_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_53_0 : PLift (cut 59 53 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_53_0 : cut 59 53 0 14 = true := vizMemCalc_run_59_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_53_1 : PLift (cut 59 53 14 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_53_1 : cut 59 53 14 9 = true := vizMemCalc_run_59_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_53_2 : PLift (cut 59 53 23 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_53_2 : cut 59 53 23 16 = true := vizMemCalc_run_59_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_53_3 : PLift (cut 59 53 39 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_53_3 : cut 59 53 39 3 = true := vizMemCalc_run_59_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_53_4 : PLift (rest 59 53 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_53_4 : rest 59 53 42 = true := vizMemCalc_run_59_53_4.down
theorem row_59_53 : Rows 59 53 54 := single (bind run_59_53_0 (bind run_59_53_1 (bind run_59_53_2 (bind run_59_53_3 run_59_53_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_66_0 : PLift (cut 59 66 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_66_0 : cut 59 66 0 7 = true := vizMemCalc_run_59_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_66_1 : PLift (rest 59 66 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_66_1 : rest 59 66 7 = true := vizMemCalc_run_59_66_1.down
theorem row_59_66 : Rows 59 66 67 := single (bind run_59_66_0 run_59_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_103 : PLift (many 59 103 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_59_103 : many 59 103 3 = true := vizMemCalc_run_59_103.down
theorem row_59_103 : Rows 59 103 106 := block run_59_103

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_54_0 : PLift (cut 63 54 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_54_0 : cut 63 54 0 10 = true := vizMemCalc_run_63_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_54_1 : PLift (rest 63 54 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_54_1 : rest 63 54 10 = true := vizMemCalc_run_63_54_1.down
theorem row_63_54 : Rows 63 54 55 := single (bind run_63_54_0 run_63_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_60_0 : PLift (cut 63 60 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_60_0 : cut 63 60 0 4 = true := vizMemCalc_run_63_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_60_1 : PLift (cut 63 60 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_60_1 : cut 63 60 4 3 = true := vizMemCalc_run_63_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_60_2 : PLift (rest 63 60 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_60_2 : rest 63 60 7 = true := vizMemCalc_run_63_60_2.down
theorem row_63_60 : Rows 63 60 61 := single (bind run_63_60_0 (bind run_63_60_1 run_63_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_6_0 : PLift (rest 67 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_6_0 : rest 67 6 0 = true := vizMemCalc_run_67_6_0.down
theorem row_67_6 : Rows 67 6 7 := single run_67_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_5 : PLift (many 68 5 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_5 : many 68 5 4 = true := vizMemCalc_run_68_5.down
theorem row_68_5 : Rows 68 5 9 := block run_68_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_79_0 : PLift (cut 69 79 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_79_0 : cut 69 79 0 7 = true := vizMemCalc_run_69_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_79_1 : PLift (cut 69 79 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_79_1 : cut 69 79 7 4 = true := vizMemCalc_run_69_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_79_2 : PLift (cut 69 79 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_79_2 : cut 69 79 11 7 = true := vizMemCalc_run_69_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_79_3 : PLift (rest 69 79 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_79_3 : rest 69 79 18 = true := vizMemCalc_run_69_79_3.down
theorem row_69_79 : Rows 69 79 80 := single (bind run_69_79_0 (bind run_69_79_1 (bind run_69_79_2 run_69_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_106 : PLift (many 69 106 19 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_106 : many 69 106 19 = true := vizMemCalc_run_69_106.down
theorem row_69_106 : Rows 69 106 125 := block run_69_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_6_0 : PLift (rest 70 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_6_0 : rest 70 6 0 = true := vizMemCalc_run_70_6_0.down
theorem row_70_6 : Rows 70 6 7 := single run_70_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_22_0 : PLift (cut 72 22 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_22_0 : cut 72 22 0 10 = true := vizMemCalc_run_72_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_22_1 : PLift (cut 72 22 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_22_1 : cut 72 22 10 7 = true := vizMemCalc_run_72_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_22_2 : PLift (cut 72 22 17 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_22_2 : cut 72 22 17 15 = true := vizMemCalc_run_72_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_22_3 : PLift (rest 72 22 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_22_3 : rest 72 22 32 = true := vizMemCalc_run_72_22_3.down
theorem row_72_22 : Rows 72 22 23 := single (bind run_72_22_0 (bind run_72_22_1 (bind run_72_22_2 run_72_22_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_78_0 : PLift (rest 72 78 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_78_0 : rest 72 78 0 = true := vizMemCalc_run_72_78_0.down
theorem row_72_78 : Rows 72 78 79 := single run_72_78_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_122_0 : PLift (rest 72 122 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_122_0 : rest 72 122 0 = true := vizMemCalc_run_72_122_0.down
theorem row_72_122 : Rows 72 122 123 := single run_72_122_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_66_0 : PLift (rest 74 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_66_0 : rest 74 66 0 = true := vizMemCalc_run_74_66_0.down
theorem row_74_66 : Rows 74 66 67 := single run_74_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_23_0 : PLift (cut 75 23 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_23_0 : cut 75 23 0 18 = true := vizMemCalc_run_75_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_23_1 : PLift (cut 75 23 18 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_23_1 : cut 75 23 18 9 = true := vizMemCalc_run_75_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_23_2 : PLift (cut 75 23 27 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_23_2 : cut 75 23 27 3 = true := vizMemCalc_run_75_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_23_3 : PLift (cut 75 23 30 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_23_3 : cut 75 23 30 5 = true := vizMemCalc_run_75_23_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_23_4 : PLift (rest 75 23 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_23_4 : rest 75 23 35 = true := vizMemCalc_run_75_23_4.down
theorem row_75_23 : Rows 75 23 24 := single (bind run_75_23_0 (bind run_75_23_1 (bind run_75_23_2 (bind run_75_23_3 run_75_23_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_86_0 : PLift (cut 75 86 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_86_0 : cut 75 86 0 10 = true := vizMemCalc_run_75_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_86_1 : PLift (cut 75 86 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_86_1 : cut 75 86 10 4 = true := vizMemCalc_run_75_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_86_2 : PLift (rest 75 86 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_86_2 : rest 75 86 14 = true := vizMemCalc_run_75_86_2.down
theorem row_75_86 : Rows 75 86 87 := single (bind run_75_86_0 (bind run_75_86_1 run_75_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_5_0 : PLift (cut 76 5 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_5_0 : cut 76 5 0 10 = true := vizMemCalc_run_76_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_5_1 : PLift (cut 76 5 10 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_5_1 : cut 76 5 10 16 = true := vizMemCalc_run_76_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_5_2 : PLift (cut 76 5 26 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_5_2 : cut 76 5 26 9 = true := vizMemCalc_run_76_5_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_5_3 : PLift (rest 76 5 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_5_3 : rest 76 5 35 = true := vizMemCalc_run_76_5_3.down
theorem row_76_5 : Rows 76 5 6 := single (bind run_76_5_0 (bind run_76_5_1 (bind run_76_5_2 run_76_5_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_7_0 : PLift (rest 76 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_7_0 : rest 76 7 0 = true := vizMemCalc_run_76_7_0.down
theorem row_76_7 : Rows 76 7 8 := single run_76_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_0 : PLift (cut 76 57 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_0 : cut 76 57 0 3 = true := vizMemCalc_run_76_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_1 : PLift (cut 76 57 3 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_1 : cut 76 57 3 5 = true := vizMemCalc_run_76_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_2 : PLift (cut 76 57 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_2 : cut 76 57 8 7 = true := vizMemCalc_run_76_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_3 : PLift (cut 76 57 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_3 : cut 76 57 15 7 = true := vizMemCalc_run_76_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_4 : PLift (cut 76 57 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_4 : cut 76 57 22 11 = true := vizMemCalc_run_76_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_5 : PLift (cut 76 57 33 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_5 : cut 76 57 33 5 = true := vizMemCalc_run_76_57_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_6 : PLift (cut 76 57 38 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_6 : cut 76 57 38 1 = true := vizMemCalc_run_76_57_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_7 : PLift (cut 76 57 39 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_7 : cut 76 57 39 2 = true := vizMemCalc_run_76_57_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_8 : PLift (cut 76 57 41 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_57_8 : cut 76 57 41 5 = true := vizMemCalc_run_76_57_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_57_9 : PLift (rest 76 57 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_57_9 : rest 76 57 46 = true := vizMemCalc_run_76_57_9.down
theorem row_76_57 : Rows 76 57 58 := single (bind run_76_57_0 (bind run_76_57_1 (bind run_76_57_2 (bind run_76_57_3 (bind run_76_57_4 (bind run_76_57_5 (bind run_76_57_6 (bind run_76_57_7 (bind run_76_57_8 run_76_57_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_104 : PLift (many 76 104 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_76_104 : many 76 104 2 = true := vizMemCalc_run_76_104.down
theorem row_76_104 : Rows 76 104 106 := block run_76_104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_82_0 : PLift (cut 80 82 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_82_0 : cut 80 82 0 16 = true := vizMemCalc_run_80_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_82_1 : PLift (cut 80 82 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_82_1 : cut 80 82 16 11 = true := vizMemCalc_run_80_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_82_2 : PLift (rest 80 82 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_82_2 : rest 80 82 27 = true := vizMemCalc_run_80_82_2.down
theorem row_80_82 : Rows 80 82 83 := single (bind run_80_82_0 (bind run_80_82_1 run_80_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_108_0 : PLift (rest 82 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_108_0 : rest 82 108 0 = true := vizMemCalc_run_82_108_0.down
theorem row_82_108 : Rows 82 108 109 := single run_82_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_10_0 : PLift (rest 84 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_10_0 : rest 84 10 0 = true := vizMemCalc_run_84_10_0.down
theorem row_84_10 : Rows 84 10 11 := single run_84_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_8_0 : PLift (cut 85 8 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_8_0 : cut 85 8 0 7 = true := vizMemCalc_run_85_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_8_1 : PLift (rest 85 8 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_8_1 : rest 85 8 7 = true := vizMemCalc_run_85_8_1.down
theorem row_85_8 : Rows 85 8 9 := single (bind run_85_8_0 run_85_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_53_0 : PLift (cut 86 53 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_53_0 : cut 86 53 0 9 = true := vizMemCalc_run_86_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_53_1 : PLift (rest 86 53 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_53_1 : rest 86 53 9 = true := vizMemCalc_run_86_53_1.down
theorem row_86_53 : Rows 86 53 54 := single (bind run_86_53_0 run_86_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_77_0 : PLift (cut 86 77 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_77_0 : cut 86 77 0 3 = true := vizMemCalc_run_86_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_77_1 : PLift (rest 86 77 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_77_1 : rest 86 77 3 = true := vizMemCalc_run_86_77_1.down
theorem row_86_77 : Rows 86 77 78 := single (bind run_86_77_0 run_86_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_19_0 : PLift (rest 88 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_19_0 : rest 88 19 0 = true := vizMemCalc_run_88_19_0.down
theorem row_88_19 : Rows 88 19 20 := single run_88_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_46_0 : PLift (cut 88 46 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_46_0 : cut 88 46 0 29 = true := vizMemCalc_run_88_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_46_1 : PLift (cut 88 46 29 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_46_1 : cut 88 46 29 11 = true := vizMemCalc_run_88_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_46_2 : PLift (cut 88 46 40 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_46_2 : cut 88 46 40 5 = true := vizMemCalc_run_88_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_46_3 : PLift (rest 88 46 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_46_3 : rest 88 46 45 = true := vizMemCalc_run_88_46_3.down
theorem row_88_46 : Rows 88 46 47 := single (bind run_88_46_0 (bind run_88_46_1 (bind run_88_46_2 run_88_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_10_0 : PLift (rest 89 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_10_0 : rest 89 10 0 = true := vizMemCalc_run_89_10_0.down
theorem row_89_10 : Rows 89 10 11 := single run_89_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_92_6 : PLift (many 92 6 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_92_6 : many 92 6 5 = true := vizMemCalc_run_92_6.down
theorem row_92_6 : Rows 92 6 11 := block run_92_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_103_0 : PLift (cut 97 103 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_103_0 : cut 97 103 0 8 = true := vizMemCalc_run_97_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_103_1 : PLift (rest 97 103 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_103_1 : rest 97 103 8 = true := vizMemCalc_run_97_103_1.down
theorem row_97_103 : Rows 97 103 104 := single (bind run_97_103_0 run_97_103_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_16_0 : PLift (rest 98 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_16_0 : rest 98 16 0 = true := vizMemCalc_run_98_16_0.down
theorem row_98_16 : Rows 98 16 17 := single run_98_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_48_0 : PLift (cut 98 48 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_48_0 : cut 98 48 0 18 = true := vizMemCalc_run_98_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_48_1 : PLift (cut 98 48 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_48_1 : cut 98 48 18 8 = true := vizMemCalc_run_98_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_48_2 : PLift (rest 98 48 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_48_2 : rest 98 48 26 = true := vizMemCalc_run_98_48_2.down
theorem row_98_48 : Rows 98 48 49 := single (bind run_98_48_0 (bind run_98_48_1 run_98_48_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_73_0 : PLift (cut 98 73 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_73_0 : cut 98 73 0 11 = true := vizMemCalc_run_98_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_73_1 : PLift (rest 98 73 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_73_1 : rest 98 73 11 = true := vizMemCalc_run_98_73_1.down
theorem row_98_73 : Rows 98 73 74 := single (bind run_98_73_0 run_98_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_22_0 : PLift (cut 103 22 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_22_0 : cut 103 22 0 10 = true := vizMemCalc_run_103_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_22_1 : PLift (cut 103 22 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_22_1 : cut 103 22 10 10 = true := vizMemCalc_run_103_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_22_2 : PLift (rest 103 22 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_22_2 : rest 103 22 20 = true := vizMemCalc_run_103_22_2.down
theorem row_103_22 : Rows 103 22 23 := single (bind run_103_22_0 (bind run_103_22_1 run_103_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_8_0 : PLift (cut 105 8 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_8_0 : cut 105 8 0 20 = true := vizMemCalc_run_105_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_8_1 : PLift (rest 105 8 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_8_1 : rest 105 8 20 = true := vizMemCalc_run_105_8_1.down
theorem row_105_8 : Rows 105 8 9 := single (bind run_105_8_0 run_105_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_19_0 : PLift (cut 105 19 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_19_0 : cut 105 19 0 14 = true := vizMemCalc_run_105_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_19_1 : PLift (cut 105 19 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_19_1 : cut 105 19 14 1 = true := vizMemCalc_run_105_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_19_2 : PLift (cut 105 19 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_19_2 : cut 105 19 15 5 = true := vizMemCalc_run_105_19_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_19_3 : PLift (cut 105 19 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_19_3 : cut 105 19 20 4 = true := vizMemCalc_run_105_19_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_19_4 : PLift (cut 105 19 24 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_19_4 : cut 105 19 24 7 = true := vizMemCalc_run_105_19_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_19_5 : PLift (rest 105 19 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_19_5 : rest 105 19 31 = true := vizMemCalc_run_105_19_5.down
theorem row_105_19 : Rows 105 19 20 := single (bind run_105_19_0 (bind run_105_19_1 (bind run_105_19_2 (bind run_105_19_3 (bind run_105_19_4 run_105_19_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_120_0 : PLift (cut 105 120 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_120_0 : cut 105 120 0 8 = true := vizMemCalc_run_105_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_120_1 : PLift (rest 105 120 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_120_1 : rest 105 120 8 = true := vizMemCalc_run_105_120_1.down
theorem row_105_120 : Rows 105 120 121 := single (bind run_105_120_0 run_105_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_42_0 : PLift (cut 118 42 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_42_0 : cut 118 42 0 20 = true := vizMemCalc_run_118_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_42_1 : PLift (cut 118 42 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_42_1 : cut 118 42 20 6 = true := vizMemCalc_run_118_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_42_2 : PLift (rest 118 42 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_42_2 : rest 118 42 26 = true := vizMemCalc_run_118_42_2.down
theorem row_118_42 : Rows 118 42 43 := single (bind run_118_42_0 (bind run_118_42_1 run_118_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_33_0 : PLift (cut 119 33 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_33_0 : cut 119 33 0 28 = true := vizMemCalc_run_119_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_33_1 : PLift (rest 119 33 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_33_1 : rest 119 33 28 = true := vizMemCalc_run_119_33_1.down
theorem row_119_33 : Rows 119 33 34 := single (bind run_119_33_0 run_119_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_83_0 : PLift (rest 122 83 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_83_0 : rest 122 83 0 = true := vizMemCalc_run_122_83_0.down
theorem row_122_83 : Rows 122 83 84 := single run_122_83_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_33_0 : PLift (cut 123 33 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_33_0 : cut 123 33 0 4 = true := vizMemCalc_run_123_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_33_1 : PLift (cut 123 33 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_33_1 : cut 123 33 4 3 = true := vizMemCalc_run_123_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_33_2 : PLift (cut 123 33 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_33_2 : cut 123 33 7 3 = true := vizMemCalc_run_123_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_33_3 : PLift (rest 123 33 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_33_3 : rest 123 33 10 = true := vizMemCalc_run_123_33_3.down
theorem row_123_33 : Rows 123 33 34 := single (bind run_123_33_0 (bind run_123_33_1 (bind run_123_33_2 run_123_33_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_29 : PLift (many 124 29 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_29 : many 124 29 2 = true := vizMemCalc_run_124_29.down
theorem row_124_29 : Rows 124 29 31 := block run_124_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_20_0 : PLift (rest 125 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_20_0 : rest 125 20 0 = true := vizMemCalc_run_125_20_0.down
theorem row_125_20 : Rows 125 20 21 := single run_125_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_6_0 : PLift (cut 127 6 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_6_0 : cut 127 6 0 5 = true := vizMemCalc_run_127_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_6_1 : PLift (cut 127 6 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_6_1 : cut 127 6 5 6 = true := vizMemCalc_run_127_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_6_2 : PLift (rest 127 6 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_6_2 : rest 127 6 11 = true := vizMemCalc_run_127_6_2.down
theorem row_127_6 : Rows 127 6 7 := single (bind run_127_6_0 (bind run_127_6_1 run_127_6_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_14_0 : PLift (cut 128 14 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_14_0 : cut 128 14 0 5 = true := vizMemCalc_run_128_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_14_1 : PLift (cut 128 14 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_14_1 : cut 128 14 5 3 = true := vizMemCalc_run_128_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_14_2 : PLift (rest 128 14 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_14_2 : rest 128 14 8 = true := vizMemCalc_run_128_14_2.down
theorem row_128_14 : Rows 128 14 15 := single (bind run_128_14_0 (bind run_128_14_1 run_128_14_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_32_0 : PLift (cut 128 32 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_32_0 : cut 128 32 0 20 = true := vizMemCalc_run_128_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_32_1 : PLift (rest 128 32 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_32_1 : rest 128 32 20 = true := vizMemCalc_run_128_32_1.down
theorem row_128_32 : Rows 128 32 33 := single (bind run_128_32_0 run_128_32_1)


end KTen.SupportBatch
