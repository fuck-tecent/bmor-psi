import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_7_0 : PLift (rest 17 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_17_7_0 : rest 17 7 0 = true := vizMemCalc_run_17_7_0.down
theorem row_17_7 : Rows 17 7 8 := single run_17_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_8 : PLift (many 19 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_19_8 : many 19 8 2 = true := vizMemCalc_run_19_8.down
theorem row_19_8 : Rows 19 8 10 := block run_19_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_6 : PLift (many 21 6 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_21_6 : many 21 6 5 = true := vizMemCalc_run_21_6.down
theorem row_21_6 : Rows 21 6 11 := block run_21_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_7 : PLift (many 23 7 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_7 : many 23 7 3 = true := vizMemCalc_run_23_7.down
theorem row_23_7 : Rows 23 7 10 := block run_23_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_46 : PLift (many 25 46 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_46 : many 25 46 2 = true := vizMemCalc_run_25_46.down
theorem row_25_46 : Rows 25 46 48 := block run_25_46

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_16_0 : PLift (cut 26 16 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_16_0 : cut 26 16 0 24 = true := vizMemCalc_run_26_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_16_1 : PLift (rest 26 16 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_16_1 : rest 26 16 24 = true := vizMemCalc_run_26_16_1.down
theorem row_26_16 : Rows 26 16 17 := single (bind run_26_16_0 run_26_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_33 : PLift (many 26 33 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_33 : many 26 33 2 = true := vizMemCalc_run_26_33.down
theorem row_26_33 : Rows 26 33 35 := block run_26_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_43_0 : PLift (rest 36 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_43_0 : rest 36 43 0 = true := vizMemCalc_run_36_43_0.down
theorem row_36_43 : Rows 36 43 44 := single run_36_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_58 : PLift (many 37 58 26 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_58 : many 37 58 26 = true := vizMemCalc_run_37_58.down
theorem row_37_58 : Rows 37 58 84 := block run_37_58

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_42_5 : PLift (many 42 5 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_42_5 : many 42 5 7 = true := vizMemCalc_run_42_5.down
theorem row_42_5 : Rows 42 5 12 := block run_42_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_11_0 : PLift (rest 46 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_11_0 : rest 46 11 0 = true := vizMemCalc_run_46_11_0.down
theorem row_46_11 : Rows 46 11 12 := single run_46_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_41_0 : PLift (cut 46 41 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_41_0 : cut 46 41 0 15 = true := vizMemCalc_run_46_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_41_1 : PLift (cut 46 41 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_41_1 : cut 46 41 15 4 = true := vizMemCalc_run_46_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_41_2 : PLift (cut 46 41 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_41_2 : cut 46 41 19 6 = true := vizMemCalc_run_46_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_41_3 : PLift (cut 46 41 25 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_41_3 : cut 46 41 25 5 = true := vizMemCalc_run_46_41_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_41_4 : PLift (rest 46 41 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_41_4 : rest 46 41 30 = true := vizMemCalc_run_46_41_4.down
theorem row_46_41 : Rows 46 41 42 := single (bind run_46_41_0 (bind run_46_41_1 (bind run_46_41_2 (bind run_46_41_3 run_46_41_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_55_0 : PLift (cut 46 55 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_55_0 : cut 46 55 0 15 = true := vizMemCalc_run_46_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_55_1 : PLift (cut 46 55 15 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_55_1 : cut 46 55 15 13 = true := vizMemCalc_run_46_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_55_2 : PLift (rest 46 55 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_55_2 : rest 46 55 28 = true := vizMemCalc_run_46_55_2.down
theorem row_46_55 : Rows 46 55 56 := single (bind run_46_55_0 (bind run_46_55_1 run_46_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_60_0 : PLift (cut 46 60 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_60_0 : cut 46 60 0 16 = true := vizMemCalc_run_46_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_60_1 : PLift (cut 46 60 16 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_60_1 : cut 46 60 16 13 = true := vizMemCalc_run_46_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_60_2 : PLift (rest 46 60 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_60_2 : rest 46 60 29 = true := vizMemCalc_run_46_60_2.down
theorem row_46_60 : Rows 46 60 61 := single (bind run_46_60_0 (bind run_46_60_1 run_46_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_65_0 : PLift (rest 46 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_65_0 : rest 46 65 0 = true := vizMemCalc_run_46_65_0.down
theorem row_46_65 : Rows 46 65 66 := single run_46_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_53_0 : PLift (cut 47 53 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_53_0 : cut 47 53 0 10 = true := vizMemCalc_run_47_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_53_1 : PLift (cut 47 53 10 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_53_1 : cut 47 53 10 8 = true := vizMemCalc_run_47_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_53_2 : PLift (cut 47 53 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_53_2 : cut 47 53 18 8 = true := vizMemCalc_run_47_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_53_3 : PLift (cut 47 53 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_53_3 : cut 47 53 26 6 = true := vizMemCalc_run_47_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_53_4 : PLift (rest 47 53 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_53_4 : rest 47 53 32 = true := vizMemCalc_run_47_53_4.down
theorem row_47_53 : Rows 47 53 54 := single (bind run_47_53_0 (bind run_47_53_1 (bind run_47_53_2 (bind run_47_53_3 run_47_53_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_28_0 : PLift (cut 48 28 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_28_0 : cut 48 28 0 13 = true := vizMemCalc_run_48_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_28_1 : PLift (cut 48 28 13 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_28_1 : cut 48 28 13 15 = true := vizMemCalc_run_48_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_28_2 : PLift (rest 48 28 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_28_2 : rest 48 28 28 = true := vizMemCalc_run_48_28_2.down
theorem row_48_28 : Rows 48 28 29 := single (bind run_48_28_0 (bind run_48_28_1 run_48_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_84_0 : PLift (cut 49 84 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_84_0 : cut 49 84 0 16 = true := vizMemCalc_run_49_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_84_1 : PLift (rest 49 84 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_84_1 : rest 49 84 16 = true := vizMemCalc_run_49_84_1.down
theorem row_49_84 : Rows 49 84 85 := single (bind run_49_84_0 run_49_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_129_0 : PLift (cut 50 129 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_129_0 : cut 50 129 0 10 = true := vizMemCalc_run_50_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_129_1 : PLift (rest 50 129 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_129_1 : rest 50 129 10 = true := vizMemCalc_run_50_129_1.down
theorem row_50_129 : Rows 50 129 130 := single (bind run_50_129_0 run_50_129_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_7_0 : PLift (cut 52 7 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_7_0 : cut 52 7 0 24 = true := vizMemCalc_run_52_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_7_1 : PLift (cut 52 7 24 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_7_1 : cut 52 7 24 8 = true := vizMemCalc_run_52_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_7_2 : PLift (rest 52 7 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_7_2 : rest 52 7 32 = true := vizMemCalc_run_52_7_2.down
theorem row_52_7 : Rows 52 7 8 := single (bind run_52_7_0 (bind run_52_7_1 run_52_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_76_0 : PLift (cut 52 76 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_76_0 : cut 52 76 0 9 = true := vizMemCalc_run_52_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_76_1 : PLift (cut 52 76 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_76_1 : cut 52 76 9 5 = true := vizMemCalc_run_52_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_76_2 : PLift (cut 52 76 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_76_2 : cut 52 76 14 5 = true := vizMemCalc_run_52_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_76_3 : PLift (rest 52 76 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_76_3 : rest 52 76 19 = true := vizMemCalc_run_52_76_3.down
theorem row_52_76 : Rows 52 76 77 := single (bind run_52_76_0 (bind run_52_76_1 (bind run_52_76_2 run_52_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_99_0 : PLift (cut 52 99 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_99_0 : cut 52 99 0 7 = true := vizMemCalc_run_52_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_99_1 : PLift (rest 52 99 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_99_1 : rest 52 99 7 = true := vizMemCalc_run_52_99_1.down
theorem row_52_99 : Rows 52 99 100 := single (bind run_52_99_0 run_52_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_14_0 : PLift (cut 54 14 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_14_0 : cut 54 14 0 6 = true := vizMemCalc_run_54_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_14_1 : PLift (cut 54 14 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_14_1 : cut 54 14 6 4 = true := vizMemCalc_run_54_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_14_2 : PLift (rest 54 14 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_14_2 : rest 54 14 10 = true := vizMemCalc_run_54_14_2.down
theorem row_54_14 : Rows 54 14 15 := single (bind run_54_14_0 (bind run_54_14_1 run_54_14_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_45_0 : PLift (cut 54 45 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_45_0 : cut 54 45 0 8 = true := vizMemCalc_run_54_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_45_1 : PLift (cut 54 45 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_45_1 : cut 54 45 8 7 = true := vizMemCalc_run_54_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_45_2 : PLift (cut 54 45 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_45_2 : cut 54 45 15 5 = true := vizMemCalc_run_54_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_45_3 : PLift (cut 54 45 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_45_3 : cut 54 45 20 6 = true := vizMemCalc_run_54_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_45_4 : PLift (cut 54 45 26 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_45_4 : cut 54 45 26 3 = true := vizMemCalc_run_54_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_45_5 : PLift (rest 54 45 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_45_5 : rest 54 45 29 = true := vizMemCalc_run_54_45_5.down
theorem row_54_45 : Rows 54 45 46 := single (bind run_54_45_0 (bind run_54_45_1 (bind run_54_45_2 (bind run_54_45_3 (bind run_54_45_4 run_54_45_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_80_0 : PLift (cut 54 80 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_80_0 : cut 54 80 0 16 = true := vizMemCalc_run_54_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_80_1 : PLift (cut 54 80 16 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_80_1 : cut 54 80 16 10 = true := vizMemCalc_run_54_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_80_2 : PLift (rest 54 80 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_80_2 : rest 54 80 26 = true := vizMemCalc_run_54_80_2.down
theorem row_54_80 : Rows 54 80 81 := single (bind run_54_80_0 (bind run_54_80_1 run_54_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_31_0 : PLift (cut 55 31 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_31_0 : cut 55 31 0 9 = true := vizMemCalc_run_55_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_31_1 : PLift (cut 55 31 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_31_1 : cut 55 31 9 7 = true := vizMemCalc_run_55_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_31_2 : PLift (cut 55 31 16 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_31_2 : cut 55 31 16 16 = true := vizMemCalc_run_55_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_31_3 : PLift (rest 55 31 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_31_3 : rest 55 31 32 = true := vizMemCalc_run_55_31_3.down
theorem row_55_31 : Rows 55 31 32 := single (bind run_55_31_0 (bind run_55_31_1 (bind run_55_31_2 run_55_31_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_22_0 : PLift (cut 58 22 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_22_0 : cut 58 22 0 39 = true := vizMemCalc_run_58_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_22_1 : PLift (rest 58 22 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_22_1 : rest 58 22 39 = true := vizMemCalc_run_58_22_1.down
theorem row_58_22 : Rows 58 22 23 := single (bind run_58_22_0 run_58_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_34_0 : PLift (cut 58 34 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_34_0 : cut 58 34 0 25 = true := vizMemCalc_run_58_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_34_1 : PLift (cut 58 34 25 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_34_1 : cut 58 34 25 13 = true := vizMemCalc_run_58_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_34_2 : PLift (cut 58 34 38 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_34_2 : cut 58 34 38 6 = true := vizMemCalc_run_58_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_34_3 : PLift (rest 58 34 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_34_3 : rest 58 34 44 = true := vizMemCalc_run_58_34_3.down
theorem row_58_34 : Rows 58 34 35 := single (bind run_58_34_0 (bind run_58_34_1 (bind run_58_34_2 run_58_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_40_0 : PLift (cut 59 40 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_40_0 : cut 59 40 0 17 = true := vizMemCalc_run_59_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_40_1 : PLift (cut 59 40 17 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_40_1 : cut 59 40 17 8 = true := vizMemCalc_run_59_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_40_2 : PLift (cut 59 40 25 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_40_2 : cut 59 40 25 7 = true := vizMemCalc_run_59_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_40_3 : PLift (rest 59 40 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_40_3 : rest 59 40 32 = true := vizMemCalc_run_59_40_3.down
theorem row_59_40 : Rows 59 40 41 := single (bind run_59_40_0 (bind run_59_40_1 (bind run_59_40_2 run_59_40_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_0 : PLift (cut 59 42 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_0 : cut 59 42 0 7 = true := vizMemCalc_run_59_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_1 : PLift (cut 59 42 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_1 : cut 59 42 7 8 = true := vizMemCalc_run_59_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_2 : PLift (cut 59 42 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_2 : cut 59 42 15 6 = true := vizMemCalc_run_59_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_3 : PLift (cut 59 42 21 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_3 : cut 59 42 21 2 = true := vizMemCalc_run_59_42_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_4 : PLift (cut 59 42 23 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_4 : cut 59 42 23 2 = true := vizMemCalc_run_59_42_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_5 : PLift (cut 59 42 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_5 : cut 59 42 25 1 = true := vizMemCalc_run_59_42_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_6 : PLift (cut 59 42 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_6 : cut 59 42 26 4 = true := vizMemCalc_run_59_42_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_7 : PLift (cut 59 42 30 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_7 : cut 59 42 30 3 = true := vizMemCalc_run_59_42_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_8 : PLift (cut 59 42 33 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_8 : cut 59 42 33 3 = true := vizMemCalc_run_59_42_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_9 : PLift (cut 59 42 36 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_42_9 : cut 59 42 36 6 = true := vizMemCalc_run_59_42_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_42_10 : PLift (rest 59 42 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_42_10 : rest 59 42 42 = true := vizMemCalc_run_59_42_10.down
theorem row_59_42 : Rows 59 42 43 := single (bind run_59_42_0 (bind run_59_42_1 (bind run_59_42_2 (bind run_59_42_3 (bind run_59_42_4 (bind run_59_42_5 (bind run_59_42_6 (bind run_59_42_7 (bind run_59_42_8 (bind run_59_42_9 run_59_42_10))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_76_0 : PLift (rest 59 76 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_76_0 : rest 59 76 0 = true := vizMemCalc_run_59_76_0.down
theorem row_59_76 : Rows 59 76 77 := single run_59_76_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_112 : PLift (many 59 112 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_59_112 : many 59 112 3 = true := vizMemCalc_run_59_112.down
theorem row_59_112 : Rows 59 112 115 := block run_59_112

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_29 : PLift (many 66 29 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_29 : many 66 29 2 = true := vizMemCalc_run_66_29.down
theorem row_66_29 : Rows 66 29 31 := block run_66_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_47_0 : PLift (rest 67 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_47_0 : rest 67 47 0 = true := vizMemCalc_run_67_47_0.down
theorem row_67_47 : Rows 67 47 48 := single run_67_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_59_0 : PLift (cut 67 59 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_59_0 : cut 67 59 0 5 = true := vizMemCalc_run_67_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_59_1 : PLift (rest 67 59 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_59_1 : rest 67 59 5 = true := vizMemCalc_run_67_59_1.down
theorem row_67_59 : Rows 67 59 60 := single (bind run_67_59_0 run_67_59_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_45_0 : PLift (cut 69 45 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_45_0 : cut 69 45 0 12 = true := vizMemCalc_run_69_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_45_1 : PLift (cut 69 45 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_45_1 : cut 69 45 12 11 = true := vizMemCalc_run_69_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_45_2 : PLift (rest 69 45 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_45_2 : rest 69 45 23 = true := vizMemCalc_run_69_45_2.down
theorem row_69_45 : Rows 69 45 46 := single (bind run_69_45_0 (bind run_69_45_1 run_69_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_75_0 : PLift (cut 70 75 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_75_0 : cut 70 75 0 8 = true := vizMemCalc_run_70_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_75_1 : PLift (cut 70 75 8 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_75_1 : cut 70 75 8 12 = true := vizMemCalc_run_70_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_75_2 : PLift (rest 70 75 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_75_2 : rest 70 75 20 = true := vizMemCalc_run_70_75_2.down
theorem row_70_75 : Rows 70 75 76 := single (bind run_70_75_0 (bind run_70_75_1 run_70_75_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_76_0 : PLift (cut 70 76 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_76_0 : cut 70 76 0 7 = true := vizMemCalc_run_70_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_76_1 : PLift (cut 70 76 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_76_1 : cut 70 76 7 6 = true := vizMemCalc_run_70_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_76_2 : PLift (cut 70 76 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_76_2 : cut 70 76 13 7 = true := vizMemCalc_run_70_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_76_3 : PLift (rest 70 76 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_76_3 : rest 70 76 20 = true := vizMemCalc_run_70_76_3.down
theorem row_70_76 : Rows 70 76 77 := single (bind run_70_76_0 (bind run_70_76_1 (bind run_70_76_2 run_70_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_89 : PLift (many 70 89 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_89 : many 70 89 3 = true := vizMemCalc_run_70_89.down
theorem row_70_89 : Rows 70 89 92 := block run_70_89

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_40_0 : PLift (cut 71 40 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_40_0 : cut 71 40 0 23 = true := vizMemCalc_run_71_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_40_1 : PLift (rest 71 40 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_40_1 : rest 71 40 23 = true := vizMemCalc_run_71_40_1.down
theorem row_71_40 : Rows 71 40 41 := single (bind run_71_40_0 run_71_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_75_0 : PLift (cut 71 75 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_75_0 : cut 71 75 0 3 = true := vizMemCalc_run_71_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_75_1 : PLift (cut 71 75 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_75_1 : cut 71 75 3 6 = true := vizMemCalc_run_71_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_75_2 : PLift (cut 71 75 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_75_2 : cut 71 75 9 4 = true := vizMemCalc_run_71_75_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_75_3 : PLift (rest 71 75 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_75_3 : rest 71 75 13 = true := vizMemCalc_run_71_75_3.down
theorem row_71_75 : Rows 71 75 76 := single (bind run_71_75_0 (bind run_71_75_1 (bind run_71_75_2 run_71_75_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_63_0 : PLift (rest 72 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_63_0 : rest 72 63 0 = true := vizMemCalc_run_72_63_0.down
theorem row_72_63 : Rows 72 63 64 := single run_72_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_6_0 : PLift (rest 73 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_6_0 : rest 73 6 0 = true := vizMemCalc_run_73_6_0.down
theorem row_73_6 : Rows 73 6 7 := single run_73_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_75_0 : PLift (cut 74 75 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_75_0 : cut 74 75 0 19 = true := vizMemCalc_run_74_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_75_1 : PLift (rest 74 75 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_75_1 : rest 74 75 19 = true := vizMemCalc_run_74_75_1.down
theorem row_74_75 : Rows 74 75 76 := single (bind run_74_75_0 run_74_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_76_0 : PLift (cut 74 76 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_76_0 : cut 74 76 0 15 = true := vizMemCalc_run_74_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_76_1 : PLift (rest 74 76 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_76_1 : rest 74 76 15 = true := vizMemCalc_run_74_76_1.down
theorem row_74_76 : Rows 74 76 77 := single (bind run_74_76_0 run_74_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_138 : PLift (many 74 138 30 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_74_138 : many 74 138 30 = true := vizMemCalc_run_74_138.down
theorem row_74_138 : Rows 74 138 168 := block run_74_138

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_21_0 : PLift (cut 75 21 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_21_0 : cut 75 21 0 8 = true := vizMemCalc_run_75_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_21_1 : PLift (cut 75 21 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_21_1 : cut 75 21 8 2 = true := vizMemCalc_run_75_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_21_2 : PLift (cut 75 21 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_21_2 : cut 75 21 10 2 = true := vizMemCalc_run_75_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_21_3 : PLift (cut 75 21 12 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_21_3 : cut 75 21 12 7 = true := vizMemCalc_run_75_21_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_21_4 : PLift (cut 75 21 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_21_4 : cut 75 21 19 6 = true := vizMemCalc_run_75_21_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_21_5 : PLift (cut 75 21 25 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_21_5 : cut 75 21 25 10 = true := vizMemCalc_run_75_21_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_21_6 : PLift (rest 75 21 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_21_6 : rest 75 21 35 = true := vizMemCalc_run_75_21_6.down
theorem row_75_21 : Rows 75 21 22 := single (bind run_75_21_0 (bind run_75_21_1 (bind run_75_21_2 (bind run_75_21_3 (bind run_75_21_4 (bind run_75_21_5 run_75_21_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_74_0 : PLift (rest 75 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_74_0 : rest 75 74 0 = true := vizMemCalc_run_75_74_0.down
theorem row_75_74 : Rows 75 74 75 := single run_75_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_100_0 : PLift (cut 76 100 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_100_0 : cut 76 100 0 8 = true := vizMemCalc_run_76_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_100_1 : PLift (rest 76 100 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_100_1 : rest 76 100 8 = true := vizMemCalc_run_76_100_1.down
theorem row_76_100 : Rows 76 100 101 := single (bind run_76_100_0 run_76_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_42_0 : PLift (cut 79 42 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_42_0 : cut 79 42 0 21 = true := vizMemCalc_run_79_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_42_1 : PLift (rest 79 42 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_42_1 : rest 79 42 21 = true := vizMemCalc_run_79_42_1.down
theorem row_79_42 : Rows 79 42 43 := single (bind run_79_42_0 run_79_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_72_0 : PLift (cut 79 72 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_72_0 : cut 79 72 0 6 = true := vizMemCalc_run_79_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_72_1 : PLift (rest 79 72 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_72_1 : rest 79 72 6 = true := vizMemCalc_run_79_72_1.down
theorem row_79_72 : Rows 79 72 73 := single (bind run_79_72_0 run_79_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_9_0 : PLift (cut 80 9 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_9_0 : cut 80 9 0 15 = true := vizMemCalc_run_80_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_9_1 : PLift (rest 80 9 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_9_1 : rest 80 9 15 = true := vizMemCalc_run_80_9_1.down
theorem row_80_9 : Rows 80 9 10 := single (bind run_80_9_0 run_80_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_24_0 : PLift (cut 81 24 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_24_0 : cut 81 24 0 18 = true := vizMemCalc_run_81_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_24_1 : PLift (rest 81 24 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_24_1 : rest 81 24 18 = true := vizMemCalc_run_81_24_1.down
theorem row_81_24 : Rows 81 24 25 := single (bind run_81_24_0 run_81_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_29_0 : PLift (rest 81 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_29_0 : rest 81 29 0 = true := vizMemCalc_run_81_29_0.down
theorem row_81_29 : Rows 81 29 30 := single run_81_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_35_0 : PLift (cut 81 35 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_35_0 : cut 81 35 0 26 = true := vizMemCalc_run_81_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_35_1 : PLift (rest 81 35 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_35_1 : rest 81 35 26 = true := vizMemCalc_run_81_35_1.down
theorem row_81_35 : Rows 81 35 36 := single (bind run_81_35_0 run_81_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_8 : PLift (many 84 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_8 : many 84 8 2 = true := vizMemCalc_run_84_8.down
theorem row_84_8 : Rows 84 8 10 := block run_84_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_80_0 : PLift (rest 84 80 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_80_0 : rest 84 80 0 = true := vizMemCalc_run_84_80_0.down
theorem row_84_80 : Rows 84 80 81 := single run_84_80_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_38 : PLift (many 85 38 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_85_38 : many 85 38 2 = true := vizMemCalc_run_85_38.down
theorem row_85_38 : Rows 85 38 40 := block run_85_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_5_0 : PLift (cut 86 5 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_5_0 : cut 86 5 0 8 = true := vizMemCalc_run_86_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_5_1 : PLift (rest 86 5 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_5_1 : rest 86 5 8 = true := vizMemCalc_run_86_5_1.down
theorem row_86_5 : Rows 86 5 6 := single (bind run_86_5_0 run_86_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_16 : PLift (many 86 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_16 : many 86 16 2 = true := vizMemCalc_run_86_16.down
theorem row_86_16 : Rows 86 16 18 := block run_86_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_44_0 : PLift (cut 86 44 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_44_0 : cut 86 44 0 19 = true := vizMemCalc_run_86_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_44_1 : PLift (rest 86 44 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_44_1 : rest 86 44 19 = true := vizMemCalc_run_86_44_1.down
theorem row_86_44 : Rows 86 44 45 := single (bind run_86_44_0 run_86_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_59_0 : PLift (cut 87 59 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_59_0 : cut 87 59 0 21 = true := vizMemCalc_run_87_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_59_1 : PLift (cut 87 59 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_59_1 : cut 87 59 21 12 = true := vizMemCalc_run_87_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_59_2 : PLift (rest 87 59 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_59_2 : rest 87 59 33 = true := vizMemCalc_run_87_59_2.down
theorem row_87_59 : Rows 87 59 60 := single (bind run_87_59_0 (bind run_87_59_1 run_87_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_87_0 : PLift (cut 97 87 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_87_0 : cut 97 87 0 13 = true := vizMemCalc_run_97_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_87_1 : PLift (cut 97 87 13 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_87_1 : cut 97 87 13 3 = true := vizMemCalc_run_97_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_87_2 : PLift (rest 97 87 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_87_2 : rest 97 87 16 = true := vizMemCalc_run_97_87_2.down
theorem row_97_87 : Rows 97 87 88 := single (bind run_97_87_0 (bind run_97_87_1 run_97_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_47_0 : PLift (cut 98 47 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_47_0 : cut 98 47 0 13 = true := vizMemCalc_run_98_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_47_1 : PLift (rest 98 47 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_47_1 : rest 98 47 13 = true := vizMemCalc_run_98_47_1.down
theorem row_98_47 : Rows 98 47 48 := single (bind run_98_47_0 run_98_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_108_0 : PLift (rest 101 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_108_0 : rest 101 108 0 = true := vizMemCalc_run_101_108_0.down
theorem row_101_108 : Rows 101 108 109 := single run_101_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_41_0 : PLift (cut 102 41 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_41_0 : cut 102 41 0 23 = true := vizMemCalc_run_102_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_41_1 : PLift (rest 102 41 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_41_1 : rest 102 41 23 = true := vizMemCalc_run_102_41_1.down
theorem row_102_41 : Rows 102 41 42 := single (bind run_102_41_0 run_102_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_91_0 : PLift (cut 105 91 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_91_0 : cut 105 91 0 17 = true := vizMemCalc_run_105_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_91_1 : PLift (cut 105 91 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_91_1 : cut 105 91 17 5 = true := vizMemCalc_run_105_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_91_2 : PLift (rest 105 91 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_91_2 : rest 105 91 22 = true := vizMemCalc_run_105_91_2.down
theorem row_105_91 : Rows 105 91 92 := single (bind run_105_91_0 (bind run_105_91_1 run_105_91_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_15_0 : PLift (rest 109 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_15_0 : rest 109 15 0 = true := vizMemCalc_run_109_15_0.down
theorem row_109_15 : Rows 109 15 16 := single run_109_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_59 : PLift (many 109 59 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_59 : many 109 59 2 = true := vizMemCalc_run_109_59.down
theorem row_109_59 : Rows 109 59 61 := block run_109_59

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_114_0 : PLift (many 114 0 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_114_0 : many 114 0 6 = true := vizMemCalc_run_114_0.down
theorem row_114_0 : Rows 114 0 6 := block run_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_101_0 : PLift (rest 118 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_101_0 : rest 118 101 0 = true := vizMemCalc_run_118_101_0.down
theorem row_118_101 : Rows 118 101 102 := single run_118_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_111_0 : PLift (cut 118 111 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_111_0 : cut 118 111 0 11 = true := vizMemCalc_run_118_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_111_1 : PLift (rest 118 111 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_111_1 : rest 118 111 11 = true := vizMemCalc_run_118_111_1.down
theorem row_118_111 : Rows 118 111 112 := single (bind run_118_111_0 run_118_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_10_0 : PLift (cut 122 10 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_10_0 : cut 122 10 0 5 = true := vizMemCalc_run_122_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_10_1 : PLift (cut 122 10 5 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_10_1 : cut 122 10 5 11 = true := vizMemCalc_run_122_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_10_2 : PLift (rest 122 10 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_10_2 : rest 122 10 16 = true := vizMemCalc_run_122_10_2.down
theorem row_122_10 : Rows 122 10 11 := single (bind run_122_10_0 (bind run_122_10_1 run_122_10_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_19_0 : PLift (cut 125 19 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_19_0 : cut 125 19 0 15 = true := vizMemCalc_run_125_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_19_1 : PLift (rest 125 19 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_19_1 : rest 125 19 15 = true := vizMemCalc_run_125_19_1.down
theorem row_125_19 : Rows 125 19 20 := single (bind run_125_19_0 run_125_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_44_0 : PLift (cut 125 44 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_44_0 : cut 125 44 0 24 = true := vizMemCalc_run_125_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_44_1 : PLift (cut 125 44 24 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_44_1 : cut 125 44 24 10 = true := vizMemCalc_run_125_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_44_2 : PLift (rest 125 44 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_44_2 : rest 125 44 34 = true := vizMemCalc_run_125_44_2.down
theorem row_125_44 : Rows 125 44 45 := single (bind run_125_44_0 (bind run_125_44_1 run_125_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_114_0 : PLift (cut 125 114 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_114_0 : cut 125 114 0 8 = true := vizMemCalc_run_125_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_114_1 : PLift (rest 125 114 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_114_1 : rest 125 114 8 = true := vizMemCalc_run_125_114_1.down
theorem row_125_114 : Rows 125 114 115 := single (bind run_125_114_0 run_125_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_40_0 : PLift (rest 128 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_40_0 : rest 128 40 0 = true := vizMemCalc_run_128_40_0.down
theorem row_128_40 : Rows 128 40 41 := single run_128_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_94_0 : PLift (cut 129 94 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_94_0 : cut 129 94 0 15 = true := vizMemCalc_run_129_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_94_1 : PLift (cut 129 94 15 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_94_1 : cut 129 94 15 8 = true := vizMemCalc_run_129_94_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_94_2 : PLift (rest 129 94 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_94_2 : rest 129 94 23 = true := vizMemCalc_run_129_94_2.down
theorem row_129_94 : Rows 129 94 95 := single (bind run_129_94_0 (bind run_129_94_1 run_129_94_2))


end KTen.SupportBatch
