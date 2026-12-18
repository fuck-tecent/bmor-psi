import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_7 : PLift (many 11 7 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_11_7 : many 11 7 2 = true := vizMemCalc_run_11_7.down
theorem row_11_7 : Rows 11 7 9 := block run_11_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_18_17 : PLift (many 18 17 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_18_17 : many 18 17 2 = true := vizMemCalc_run_18_17.down
theorem row_18_17 : Rows 18 17 19 := block run_18_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_13_0 : PLift (cut 21 13 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_21_13_0 : cut 21 13 0 17 = true := vizMemCalc_run_21_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_13_1 : PLift (rest 21 13 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_13_1 : rest 21 13 17 = true := vizMemCalc_run_21_13_1.down
theorem row_21_13 : Rows 21 13 14 := single (bind run_21_13_0 run_21_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_30_0 : PLift (rest 23 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_30_0 : rest 23 30 0 = true := vizMemCalc_run_23_30_0.down
theorem row_23_30 : Rows 23 30 31 := single run_23_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_2 : PLift (many 27 2 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_2 : many 27 2 2 = true := vizMemCalc_run_27_2.down
theorem row_27_2 : Rows 27 2 4 := block run_27_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_30_0 : PLift (rest 36 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_30_0 : rest 36 30 0 = true := vizMemCalc_run_36_30_0.down
theorem row_36_30 : Rows 36 30 31 := single run_36_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_11 : PLift (many 37 11 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_11 : many 37 11 4 = true := vizMemCalc_run_37_11.down
theorem row_37_11 : Rows 37 11 15 := block run_37_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_25_0 : PLift (cut 45 25 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_25_0 : cut 45 25 0 9 = true := vizMemCalc_run_45_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_25_1 : PLift (cut 45 25 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_25_1 : cut 45 25 9 5 = true := vizMemCalc_run_45_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_25_2 : PLift (cut 45 25 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_25_2 : cut 45 25 14 6 = true := vizMemCalc_run_45_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_25_3 : PLift (rest 45 25 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_25_3 : rest 45 25 20 = true := vizMemCalc_run_45_25_3.down
theorem row_45_25 : Rows 45 25 26 := single (bind run_45_25_0 (bind run_45_25_1 (bind run_45_25_2 run_45_25_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_75_0 : PLift (cut 45 75 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_75_0 : cut 45 75 0 7 = true := vizMemCalc_run_45_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_75_1 : PLift (cut 45 75 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_75_1 : cut 45 75 7 7 = true := vizMemCalc_run_45_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_75_2 : PLift (rest 45 75 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_75_2 : rest 45 75 14 = true := vizMemCalc_run_45_75_2.down
theorem row_45_75 : Rows 45 75 76 := single (bind run_45_75_0 (bind run_45_75_1 run_45_75_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_52_0 : PLift (cut 46 52 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_52_0 : cut 46 52 0 29 = true := vizMemCalc_run_46_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_52_1 : PLift (cut 46 52 29 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_52_1 : cut 46 52 29 12 = true := vizMemCalc_run_46_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_52_2 : PLift (rest 46 52 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_52_2 : rest 46 52 41 = true := vizMemCalc_run_46_52_2.down
theorem row_46_52 : Rows 46 52 53 := single (bind run_46_52_0 (bind run_46_52_1 run_46_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_8_0 : PLift (rest 47 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_8_0 : rest 47 8 0 = true := vizMemCalc_run_47_8_0.down
theorem row_47_8 : Rows 47 8 9 := single run_47_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_21_0 : PLift (cut 47 21 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_21_0 : cut 47 21 0 33 = true := vizMemCalc_run_47_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_21_1 : PLift (rest 47 21 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_21_1 : rest 47 21 33 = true := vizMemCalc_run_47_21_1.down
theorem row_47_21 : Rows 47 21 22 := single (bind run_47_21_0 run_47_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_79_0 : PLift (cut 48 79 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_79_0 : cut 48 79 0 3 = true := vizMemCalc_run_48_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_79_1 : PLift (cut 48 79 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_79_1 : cut 48 79 3 1 = true := vizMemCalc_run_48_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_79_2 : PLift (cut 48 79 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_79_2 : cut 48 79 4 3 = true := vizMemCalc_run_48_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_79_3 : PLift (cut 48 79 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_79_3 : cut 48 79 7 3 = true := vizMemCalc_run_48_79_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_79_4 : PLift (cut 48 79 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_79_4 : cut 48 79 10 2 = true := vizMemCalc_run_48_79_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_79_5 : PLift (cut 48 79 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_79_5 : cut 48 79 12 4 = true := vizMemCalc_run_48_79_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_79_6 : PLift (rest 48 79 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_79_6 : rest 48 79 16 = true := vizMemCalc_run_48_79_6.down
theorem row_48_79 : Rows 48 79 80 := single (bind run_48_79_0 (bind run_48_79_1 (bind run_48_79_2 (bind run_48_79_3 (bind run_48_79_4 (bind run_48_79_5 run_48_79_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_87_0 : PLift (cut 48 87 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_87_0 : cut 48 87 0 9 = true := vizMemCalc_run_48_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_87_1 : PLift (cut 48 87 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_87_1 : cut 48 87 9 2 = true := vizMemCalc_run_48_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_87_2 : PLift (cut 48 87 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_87_2 : cut 48 87 11 3 = true := vizMemCalc_run_48_87_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_87_3 : PLift (cut 48 87 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_87_3 : cut 48 87 14 6 = true := vizMemCalc_run_48_87_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_87_4 : PLift (cut 48 87 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_87_4 : cut 48 87 20 4 = true := vizMemCalc_run_48_87_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_87_5 : PLift (rest 48 87 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_87_5 : rest 48 87 24 = true := vizMemCalc_run_48_87_5.down
theorem row_48_87 : Rows 48 87 88 := single (bind run_48_87_0 (bind run_48_87_1 (bind run_48_87_2 (bind run_48_87_3 (bind run_48_87_4 run_48_87_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_29_0 : PLift (rest 49 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_29_0 : rest 49 29 0 = true := vizMemCalc_run_49_29_0.down
theorem row_49_29 : Rows 49 29 30 := single run_49_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_43_0 : PLift (cut 49 43 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_43_0 : cut 49 43 0 9 = true := vizMemCalc_run_49_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_43_1 : PLift (cut 49 43 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_43_1 : cut 49 43 9 10 = true := vizMemCalc_run_49_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_43_2 : PLift (cut 49 43 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_43_2 : cut 49 43 19 7 = true := vizMemCalc_run_49_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_43_3 : PLift (cut 49 43 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_43_3 : cut 49 43 26 10 = true := vizMemCalc_run_49_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_43_4 : PLift (rest 49 43 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_43_4 : rest 49 43 36 = true := vizMemCalc_run_49_43_4.down
theorem row_49_43 : Rows 49 43 44 := single (bind run_49_43_0 (bind run_49_43_1 (bind run_49_43_2 (bind run_49_43_3 run_49_43_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_73_0 : PLift (cut 49 73 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_73_0 : cut 49 73 0 10 = true := vizMemCalc_run_49_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_73_1 : PLift (rest 49 73 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_73_1 : rest 49 73 10 = true := vizMemCalc_run_49_73_1.down
theorem row_49_73 : Rows 49 73 74 := single (bind run_49_73_0 run_49_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_90_0 : PLift (cut 49 90 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_90_0 : cut 49 90 0 6 = true := vizMemCalc_run_49_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_90_1 : PLift (rest 49 90 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_90_1 : rest 49 90 6 = true := vizMemCalc_run_49_90_1.down
theorem row_49_90 : Rows 49 90 91 := single (bind run_49_90_0 run_49_90_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_37_0 : PLift (cut 50 37 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_37_0 : cut 50 37 0 6 = true := vizMemCalc_run_50_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_37_1 : PLift (cut 50 37 6 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_37_1 : cut 50 37 6 12 = true := vizMemCalc_run_50_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_37_2 : PLift (cut 50 37 18 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_37_2 : cut 50 37 18 18 = true := vizMemCalc_run_50_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_37_3 : PLift (rest 50 37 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_37_3 : rest 50 37 36 = true := vizMemCalc_run_50_37_3.down
theorem row_50_37 : Rows 50 37 38 := single (bind run_50_37_0 (bind run_50_37_1 (bind run_50_37_2 run_50_37_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_22_0 : PLift (cut 52 22 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_22_0 : cut 52 22 0 20 = true := vizMemCalc_run_52_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_22_1 : PLift (cut 52 22 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_22_1 : cut 52 22 20 14 = true := vizMemCalc_run_52_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_22_2 : PLift (rest 52 22 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_22_2 : rest 52 22 34 = true := vizMemCalc_run_52_22_2.down
theorem row_52_22 : Rows 52 22 23 := single (bind run_52_22_0 (bind run_52_22_1 run_52_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_14 : PLift (many 56 14 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_56_14 : many 56 14 5 = true := vizMemCalc_run_56_14.down
theorem row_56_14 : Rows 56 14 19 := block run_56_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_98_0 : PLift (rest 59 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_98_0 : rest 59 98 0 = true := vizMemCalc_run_59_98_0.down
theorem row_59_98 : Rows 59 98 99 := single run_59_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_122_0 : PLift (cut 59 122 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_122_0 : cut 59 122 0 12 = true := vizMemCalc_run_59_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_122_1 : PLift (rest 59 122 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_122_1 : rest 59 122 12 = true := vizMemCalc_run_59_122_1.down
theorem row_59_122 : Rows 59 122 123 := single (bind run_59_122_0 run_59_122_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_0_0 : PLift (rest 62 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_0_0 : rest 62 0 0 = true := vizMemCalc_run_62_0_0.down
theorem row_62_0 : Rows 62 0 1 := single run_62_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_28_0 : PLift (rest 66 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_28_0 : rest 66 28 0 = true := vizMemCalc_run_66_28_0.down
theorem row_66_28 : Rows 66 28 29 := single run_66_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_30_0 : PLift (cut 70 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_30_0 : cut 70 30 0 19 = true := vizMemCalc_run_70_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_30_1 : PLift (rest 70 30 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_30_1 : rest 70 30 19 = true := vizMemCalc_run_70_30_1.down
theorem row_70_30 : Rows 70 30 31 := single (bind run_70_30_0 run_70_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_0_0 : PLift (rest 72 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_0_0 : rest 72 0 0 = true := vizMemCalc_run_72_0_0.down
theorem row_72_0 : Rows 72 0 1 := single run_72_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_27_0 : PLift (cut 72 27 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_27_0 : cut 72 27 0 15 = true := vizMemCalc_run_72_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_27_1 : PLift (rest 72 27 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_27_1 : rest 72 27 15 = true := vizMemCalc_run_72_27_1.down
theorem row_72_27 : Rows 72 27 28 := single (bind run_72_27_0 run_72_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_46_0 : PLift (cut 72 46 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_46_0 : cut 72 46 0 11 = true := vizMemCalc_run_72_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_46_1 : PLift (cut 72 46 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_46_1 : cut 72 46 11 6 = true := vizMemCalc_run_72_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_46_2 : PLift (cut 72 46 17 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_46_2 : cut 72 46 17 13 = true := vizMemCalc_run_72_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_46_3 : PLift (rest 72 46 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_46_3 : rest 72 46 30 = true := vizMemCalc_run_72_46_3.down
theorem row_72_46 : Rows 72 46 47 := single (bind run_72_46_0 (bind run_72_46_1 (bind run_72_46_2 run_72_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_85_0 : PLift (cut 72 85 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_85_0 : cut 72 85 0 12 = true := vizMemCalc_run_72_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_85_1 : PLift (cut 72 85 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_85_1 : cut 72 85 12 10 = true := vizMemCalc_run_72_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_85_2 : PLift (rest 72 85 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_85_2 : rest 72 85 22 = true := vizMemCalc_run_72_85_2.down
theorem row_72_85 : Rows 72 85 86 := single (bind run_72_85_0 (bind run_72_85_1 run_72_85_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_110 : PLift (many 72 110 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_110 : many 72 110 2 = true := vizMemCalc_run_72_110.down
theorem row_72_110 : Rows 72 110 112 := block run_72_110

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_52_0 : PLift (cut 73 52 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_52_0 : cut 73 52 0 24 = true := vizMemCalc_run_73_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_52_1 : PLift (cut 73 52 24 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_52_1 : cut 73 52 24 15 = true := vizMemCalc_run_73_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_52_2 : PLift (rest 73 52 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_52_2 : rest 73 52 39 = true := vizMemCalc_run_73_52_2.down
theorem row_73_52 : Rows 73 52 53 := single (bind run_73_52_0 (bind run_73_52_1 run_73_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_67_0 : PLift (cut 73 67 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_67_0 : cut 73 67 0 5 = true := vizMemCalc_run_73_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_67_1 : PLift (cut 73 67 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_67_1 : cut 73 67 5 6 = true := vizMemCalc_run_73_67_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_67_2 : PLift (rest 73 67 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_67_2 : rest 73 67 11 = true := vizMemCalc_run_73_67_2.down
theorem row_73_67 : Rows 73 67 68 := single (bind run_73_67_0 (bind run_73_67_1 run_73_67_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_4 : PLift (many 75 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_4 : many 75 4 2 = true := vizMemCalc_run_75_4.down
theorem row_75_4 : Rows 75 4 6 := block run_75_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_17_0 : PLift (rest 76 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_17_0 : rest 76 17 0 = true := vizMemCalc_run_76_17_0.down
theorem row_76_17 : Rows 76 17 18 := single run_76_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_101_0 : PLift (rest 76 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_101_0 : rest 76 101 0 = true := vizMemCalc_run_76_101_0.down
theorem row_76_101 : Rows 76 101 102 := single run_76_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_128_0 : PLift (cut 76 128 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_128_0 : cut 76 128 0 12 = true := vizMemCalc_run_76_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_128_1 : PLift (rest 76 128 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_128_1 : rest 76 128 12 = true := vizMemCalc_run_76_128_1.down
theorem row_76_128 : Rows 76 128 129 := single (bind run_76_128_0 run_76_128_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_24_0 : PLift (rest 78 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_24_0 : rest 78 24 0 = true := vizMemCalc_run_78_24_0.down
theorem row_78_24 : Rows 78 24 25 := single run_78_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_8 : PLift (many 79 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_8 : many 79 8 2 = true := vizMemCalc_run_79_8.down
theorem row_79_8 : Rows 79 8 10 := block run_79_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_7_0 : PLift (cut 80 7 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_7_0 : cut 80 7 0 5 = true := vizMemCalc_run_80_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_7_1 : PLift (cut 80 7 5 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_7_1 : cut 80 7 5 8 = true := vizMemCalc_run_80_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_7_2 : PLift (cut 80 7 13 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_7_2 : cut 80 7 13 2 = true := vizMemCalc_run_80_7_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_7_3 : PLift (cut 80 7 15 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_7_3 : cut 80 7 15 1 = true := vizMemCalc_run_80_7_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_7_4 : PLift (rest 80 7 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_7_4 : rest 80 7 16 = true := vizMemCalc_run_80_7_4.down
theorem row_80_7 : Rows 80 7 8 := single (bind run_80_7_0 (bind run_80_7_1 (bind run_80_7_2 (bind run_80_7_3 run_80_7_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_19_0 : PLift (cut 81 19 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_19_0 : cut 81 19 0 6 = true := vizMemCalc_run_81_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_19_1 : PLift (rest 81 19 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_19_1 : rest 81 19 6 = true := vizMemCalc_run_81_19_1.down
theorem row_81_19 : Rows 81 19 20 := single (bind run_81_19_0 run_81_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_42_0 : PLift (cut 81 42 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_42_0 : cut 81 42 0 16 = true := vizMemCalc_run_81_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_42_1 : PLift (rest 81 42 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_42_1 : rest 81 42 16 = true := vizMemCalc_run_81_42_1.down
theorem row_81_42 : Rows 81 42 43 := single (bind run_81_42_0 run_81_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_61_0 : PLift (rest 81 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_61_0 : rest 81 61 0 = true := vizMemCalc_run_81_61_0.down
theorem row_81_61 : Rows 81 61 62 := single run_81_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_34_0 : PLift (cut 82 34 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_34_0 : cut 82 34 0 25 = true := vizMemCalc_run_82_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_34_1 : PLift (rest 82 34 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_34_1 : rest 82 34 25 = true := vizMemCalc_run_82_34_1.down
theorem row_82_34 : Rows 82 34 35 := single (bind run_82_34_0 run_82_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_88_0 : PLift (rest 82 88 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_88_0 : rest 82 88 0 = true := vizMemCalc_run_82_88_0.down
theorem row_82_88 : Rows 82 88 89 := single run_82_88_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_22_0 : PLift (cut 84 22 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_22_0 : cut 84 22 0 17 = true := vizMemCalc_run_84_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_22_1 : PLift (rest 84 22 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_22_1 : rest 84 22 17 = true := vizMemCalc_run_84_22_1.down
theorem row_84_22 : Rows 84 22 23 := single (bind run_84_22_0 run_84_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_32_0 : PLift (cut 84 32 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_32_0 : cut 84 32 0 31 = true := vizMemCalc_run_84_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_32_1 : PLift (rest 84 32 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_32_1 : rest 84 32 31 = true := vizMemCalc_run_84_32_1.down
theorem row_84_32 : Rows 84 32 33 := single (bind run_84_32_0 run_84_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_47_0 : PLift (cut 86 47 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_47_0 : cut 86 47 0 19 = true := vizMemCalc_run_86_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_47_1 : PLift (rest 86 47 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_47_1 : rest 86 47 19 = true := vizMemCalc_run_86_47_1.down
theorem row_86_47 : Rows 86 47 48 := single (bind run_86_47_0 run_86_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_66_0 : PLift (cut 86 66 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_66_0 : cut 86 66 0 15 = true := vizMemCalc_run_86_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_66_1 : PLift (rest 86 66 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_66_1 : rest 86 66 15 = true := vizMemCalc_run_86_66_1.down
theorem row_86_66 : Rows 86 66 67 := single (bind run_86_66_0 run_86_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_67_0 : PLift (rest 86 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_67_0 : rest 86 67 0 = true := vizMemCalc_run_86_67_0.down
theorem row_86_67 : Rows 86 67 68 := single run_86_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_14_0 : PLift (rest 87 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_14_0 : rest 87 14 0 = true := vizMemCalc_run_87_14_0.down
theorem row_87_14 : Rows 87 14 15 := single run_87_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_20_0 : PLift (cut 88 20 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_20_0 : cut 88 20 0 24 = true := vizMemCalc_run_88_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_20_1 : PLift (rest 88 20 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_20_1 : rest 88 20 24 = true := vizMemCalc_run_88_20_1.down
theorem row_88_20 : Rows 88 20 21 := single (bind run_88_20_0 run_88_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_36_0 : PLift (cut 88 36 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_36_0 : cut 88 36 0 28 = true := vizMemCalc_run_88_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_36_1 : PLift (cut 88 36 28 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_36_1 : cut 88 36 28 20 = true := vizMemCalc_run_88_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_36_2 : PLift (rest 88 36 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_36_2 : rest 88 36 48 = true := vizMemCalc_run_88_36_2.down
theorem row_88_36 : Rows 88 36 37 := single (bind run_88_36_0 (bind run_88_36_1 run_88_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_57_0 : PLift (cut 88 57 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_57_0 : cut 88 57 0 14 = true := vizMemCalc_run_88_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_57_1 : PLift (cut 88 57 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_57_1 : cut 88 57 14 6 = true := vizMemCalc_run_88_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_57_2 : PLift (cut 88 57 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_57_2 : cut 88 57 20 5 = true := vizMemCalc_run_88_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_57_3 : PLift (cut 88 57 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_57_3 : cut 88 57 25 8 = true := vizMemCalc_run_88_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_57_4 : PLift (cut 88 57 33 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_57_4 : cut 88 57 33 9 = true := vizMemCalc_run_88_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_57_5 : PLift (rest 88 57 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_57_5 : rest 88 57 42 = true := vizMemCalc_run_88_57_5.down
theorem row_88_57 : Rows 88 57 58 := single (bind run_88_57_0 (bind run_88_57_1 (bind run_88_57_2 (bind run_88_57_3 (bind run_88_57_4 run_88_57_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_34_0 : PLift (cut 89 34 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_34_0 : cut 89 34 0 8 = true := vizMemCalc_run_89_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_34_1 : PLift (cut 89 34 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_34_1 : cut 89 34 8 4 = true := vizMemCalc_run_89_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_34_2 : PLift (cut 89 34 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_34_2 : cut 89 34 12 3 = true := vizMemCalc_run_89_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_34_3 : PLift (cut 89 34 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_34_3 : cut 89 34 15 2 = true := vizMemCalc_run_89_34_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_34_4 : PLift (cut 89 34 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_34_4 : cut 89 34 17 1 = true := vizMemCalc_run_89_34_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_34_5 : PLift (cut 89 34 18 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_34_5 : cut 89 34 18 10 = true := vizMemCalc_run_89_34_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_34_6 : PLift (rest 89 34 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_34_6 : rest 89 34 28 = true := vizMemCalc_run_89_34_6.down
theorem row_89_34 : Rows 89 34 35 := single (bind run_89_34_0 (bind run_89_34_1 (bind run_89_34_2 (bind run_89_34_3 (bind run_89_34_4 (bind run_89_34_5 run_89_34_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_24_0 : PLift (cut 90 24 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_24_0 : cut 90 24 0 11 = true := vizMemCalc_run_90_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_24_1 : PLift (cut 90 24 11 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_24_1 : cut 90 24 11 17 = true := vizMemCalc_run_90_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_24_2 : PLift (cut 90 24 28 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_24_2 : cut 90 24 28 11 = true := vizMemCalc_run_90_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_24_3 : PLift (rest 90 24 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_24_3 : rest 90 24 39 = true := vizMemCalc_run_90_24_3.down
theorem row_90_24 : Rows 90 24 25 := single (bind run_90_24_0 (bind run_90_24_1 (bind run_90_24_2 run_90_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_79_0 : PLift (cut 90 79 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_79_0 : cut 90 79 0 9 = true := vizMemCalc_run_90_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_79_1 : PLift (cut 90 79 9 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_79_1 : cut 90 79 9 11 = true := vizMemCalc_run_90_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_79_2 : PLift (rest 90 79 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_79_2 : rest 90 79 20 = true := vizMemCalc_run_90_79_2.down
theorem row_90_79 : Rows 90 79 80 := single (bind run_90_79_0 (bind run_90_79_1 run_90_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_86_0 : PLift (cut 90 86 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_86_0 : cut 90 86 0 15 = true := vizMemCalc_run_90_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_86_1 : PLift (rest 90 86 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_86_1 : rest 90 86 15 = true := vizMemCalc_run_90_86_1.down
theorem row_90_86 : Rows 90 86 87 := single (bind run_90_86_0 run_90_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_5_0 : PLift (rest 98 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_5_0 : rest 98 5 0 = true := vizMemCalc_run_98_5_0.down
theorem row_98_5 : Rows 98 5 6 := single run_98_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_97 : PLift (many 101 97 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_97 : many 101 97 7 = true := vizMemCalc_run_101_97.down
theorem row_101_97 : Rows 101 97 104 := block run_101_97

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_22_0 : PLift (cut 102 22 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_22_0 : cut 102 22 0 22 = true := vizMemCalc_run_102_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_22_1 : PLift (cut 102 22 22 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_22_1 : cut 102 22 22 15 = true := vizMemCalc_run_102_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_22_2 : PLift (rest 102 22 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_22_2 : rest 102 22 37 = true := vizMemCalc_run_102_22_2.down
theorem row_102_22 : Rows 102 22 23 := single (bind run_102_22_0 (bind run_102_22_1 run_102_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_30_0 : PLift (cut 102 30 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_30_0 : cut 102 30 0 11 = true := vizMemCalc_run_102_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_30_1 : PLift (rest 102 30 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_30_1 : rest 102 30 11 = true := vizMemCalc_run_102_30_1.down
theorem row_102_30 : Rows 102 30 31 := single (bind run_102_30_0 run_102_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_31_0 : PLift (cut 102 31 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_31_0 : cut 102 31 0 14 = true := vizMemCalc_run_102_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_31_1 : PLift (cut 102 31 14 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_31_1 : cut 102 31 14 15 = true := vizMemCalc_run_102_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_31_2 : PLift (cut 102 31 29 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_31_2 : cut 102 31 29 6 = true := vizMemCalc_run_102_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_31_3 : PLift (rest 102 31 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_31_3 : rest 102 31 35 = true := vizMemCalc_run_102_31_3.down
theorem row_102_31 : Rows 102 31 32 := single (bind run_102_31_0 (bind run_102_31_1 (bind run_102_31_2 run_102_31_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_42_0 : PLift (cut 102 42 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_42_0 : cut 102 42 0 20 = true := vizMemCalc_run_102_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_42_1 : PLift (rest 102 42 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_42_1 : rest 102 42 20 = true := vizMemCalc_run_102_42_1.down
theorem row_102_42 : Rows 102 42 43 := single (bind run_102_42_0 run_102_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_35_0 : PLift (cut 103 35 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_35_0 : cut 103 35 0 16 = true := vizMemCalc_run_103_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_35_1 : PLift (rest 103 35 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_35_1 : rest 103 35 16 = true := vizMemCalc_run_103_35_1.down
theorem row_103_35 : Rows 103 35 36 := single (bind run_103_35_0 run_103_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_3_0 : PLift (cut 104 3 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_3_0 : cut 104 3 0 4 = true := vizMemCalc_run_104_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_3_1 : PLift (rest 104 3 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_3_1 : rest 104 3 4 = true := vizMemCalc_run_104_3_1.down
theorem row_104_3 : Rows 104 3 4 := single (bind run_104_3_0 run_104_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_122_0 : PLift (cut 105 122 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_122_0 : cut 105 122 0 7 = true := vizMemCalc_run_105_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_122_1 : PLift (rest 105 122 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_122_1 : rest 105 122 7 = true := vizMemCalc_run_105_122_1.down
theorem row_105_122 : Rows 105 122 123 := single (bind run_105_122_0 run_105_122_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_123 : PLift (many 105 123 33 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_105_123 : many 105 123 33 = true := vizMemCalc_run_105_123.down
theorem row_105_123 : Rows 105 123 156 := block run_105_123

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_31_0 : PLift (cut 118 31 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_31_0 : cut 118 31 0 20 = true := vizMemCalc_run_118_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_31_1 : PLift (cut 118 31 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_31_1 : cut 118 31 20 9 = true := vizMemCalc_run_118_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_31_2 : PLift (rest 118 31 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_31_2 : rest 118 31 29 = true := vizMemCalc_run_118_31_2.down
theorem row_118_31 : Rows 118 31 32 := single (bind run_118_31_0 (bind run_118_31_1 run_118_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_40_0 : PLift (rest 118 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_40_0 : rest 118 40 0 = true := vizMemCalc_run_118_40_0.down
theorem row_118_40 : Rows 118 40 41 := single run_118_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_86_0 : PLift (cut 119 86 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_86_0 : cut 119 86 0 13 = true := vizMemCalc_run_119_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_86_1 : PLift (cut 119 86 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_86_1 : cut 119 86 13 11 = true := vizMemCalc_run_119_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_86_2 : PLift (rest 119 86 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_86_2 : rest 119 86 24 = true := vizMemCalc_run_119_86_2.down
theorem row_119_86 : Rows 119 86 87 := single (bind run_119_86_0 (bind run_119_86_1 run_119_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_118_0 : PLift (cut 119 118 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_118_0 : cut 119 118 0 11 = true := vizMemCalc_run_119_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_118_1 : PLift (rest 119 118 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_118_1 : rest 119 118 11 = true := vizMemCalc_run_119_118_1.down
theorem row_119_118 : Rows 119 118 119 := single (bind run_119_118_0 run_119_118_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_14 : PLift (many 123 14 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_123_14 : many 123 14 2 = true := vizMemCalc_run_123_14.down
theorem row_123_14 : Rows 123 14 16 := block run_123_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_19_0 : PLift (rest 123 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_19_0 : rest 123 19 0 = true := vizMemCalc_run_123_19_0.down
theorem row_123_19 : Rows 123 19 20 := single run_123_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_49 : PLift (many 124 49 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_49 : many 124 49 5 = true := vizMemCalc_run_124_49.down
theorem row_124_49 : Rows 124 49 54 := block run_124_49

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_8_0 : PLift (cut 127 8 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_8_0 : cut 127 8 0 10 = true := vizMemCalc_run_127_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_8_1 : PLift (rest 127 8 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_8_1 : rest 127 8 10 = true := vizMemCalc_run_127_8_1.down
theorem row_127_8 : Rows 127 8 9 := single (bind run_127_8_0 run_127_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_65_0 : PLift (rest 127 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_65_0 : rest 127 65 0 = true := vizMemCalc_run_127_65_0.down
theorem row_127_65 : Rows 127 65 66 := single run_127_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_70_0 : PLift (cut 129 70 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_70_0 : cut 129 70 0 12 = true := vizMemCalc_run_129_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_70_1 : PLift (cut 129 70 12 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_70_1 : cut 129 70 12 7 = true := vizMemCalc_run_129_70_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_70_2 : PLift (rest 129 70 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_70_2 : rest 129 70 19 = true := vizMemCalc_run_129_70_2.down
theorem row_129_70 : Rows 129 70 71 := single (bind run_129_70_0 (bind run_129_70_1 run_129_70_2))


end KTen.SupportBatch
