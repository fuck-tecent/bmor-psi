import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_10_0 : PLift (cut 17 10 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_17_10_0 : cut 17 10 0 10 = true := vizMemCalc_run_17_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_10_1 : PLift (rest 17 10 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_17_10_1 : rest 17 10 10 = true := vizMemCalc_run_17_10_1.down
theorem row_17_10 : Rows 17 10 11 := single (bind run_17_10_0 run_17_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_16_0 : PLift (rest 22 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_22_16_0 : rest 22 16 0 = true := vizMemCalc_run_22_16_0.down
theorem row_22_16 : Rows 22 16 17 := single run_22_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_17_0 : PLift (cut 23 17 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_17_0 : cut 23 17 0 27 = true := vizMemCalc_run_23_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_17_1 : PLift (rest 23 17 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_17_1 : rest 23 17 27 = true := vizMemCalc_run_23_17_1.down
theorem row_23_17 : Rows 23 17 18 := single (bind run_23_17_0 run_23_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_30_0 : PLift (cut 26 30 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_30_0 : cut 26 30 0 9 = true := vizMemCalc_run_26_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_30_1 : PLift (cut 26 30 9 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_30_1 : cut 26 30 9 11 = true := vizMemCalc_run_26_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_30_2 : PLift (cut 26 30 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_30_2 : cut 26 30 20 2 = true := vizMemCalc_run_26_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_30_3 : PLift (rest 26 30 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_30_3 : rest 26 30 22 = true := vizMemCalc_run_26_30_3.down
theorem row_26_30 : Rows 26 30 31 := single (bind run_26_30_0 (bind run_26_30_1 (bind run_26_30_2 run_26_30_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_19_0 : PLift (rest 45 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_19_0 : rest 45 19 0 = true := vizMemCalc_run_45_19_0.down
theorem row_45_19 : Rows 45 19 20 := single run_45_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_66 : PLift (many 45 66 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_66 : many 45 66 4 = true := vizMemCalc_run_45_66.down
theorem row_45_66 : Rows 45 66 70 := block run_45_66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_10_0 : PLift (rest 48 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_10_0 : rest 48 10 0 = true := vizMemCalc_run_48_10_0.down
theorem row_48_10 : Rows 48 10 11 := single run_48_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_3_0 : PLift (rest 49 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_3_0 : rest 49 3 0 = true := vizMemCalc_run_49_3_0.down
theorem row_49_3 : Rows 49 3 4 := single run_49_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_68_0 : PLift (cut 50 68 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_68_0 : cut 50 68 0 14 = true := vizMemCalc_run_50_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_68_1 : PLift (rest 50 68 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_68_1 : rest 50 68 14 = true := vizMemCalc_run_50_68_1.down
theorem row_50_68 : Rows 50 68 69 := single (bind run_50_68_0 run_50_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_29_0 : PLift (cut 51 29 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_29_0 : cut 51 29 0 17 = true := vizMemCalc_run_51_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_29_1 : PLift (cut 51 29 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_29_1 : cut 51 29 17 3 = true := vizMemCalc_run_51_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_29_2 : PLift (rest 51 29 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_29_2 : rest 51 29 20 = true := vizMemCalc_run_51_29_2.down
theorem row_51_29 : Rows 51 29 30 := single (bind run_51_29_0 (bind run_51_29_1 run_51_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_70_0 : PLift (rest 51 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_70_0 : rest 51 70 0 = true := vizMemCalc_run_51_70_0.down
theorem row_51_70 : Rows 51 70 71 := single run_51_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_1_0 : PLift (cut 54 1 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_1_0 : cut 54 1 0 6 = true := vizMemCalc_run_54_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_1_1 : PLift (cut 54 1 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_1_1 : cut 54 1 6 6 = true := vizMemCalc_run_54_1_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_1_2 : PLift (rest 54 1 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_1_2 : rest 54 1 12 = true := vizMemCalc_run_54_1_2.down
theorem row_54_1 : Rows 54 1 2 := single (bind run_54_1_0 (bind run_54_1_1 run_54_1_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_25_0 : PLift (cut 54 25 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_25_0 : cut 54 25 0 12 = true := vizMemCalc_run_54_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_25_1 : PLift (rest 54 25 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_25_1 : rest 54 25 12 = true := vizMemCalc_run_54_25_1.down
theorem row_54_25 : Rows 54 25 26 := single (bind run_54_25_0 run_54_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_10 : PLift (many 56 10 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_56_10 : many 56 10 4 = true := vizMemCalc_run_56_10.down
theorem row_56_10 : Rows 56 10 14 := block run_56_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_18_0 : PLift (cut 58 18 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_18_0 : cut 58 18 0 9 = true := vizMemCalc_run_58_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_18_1 : PLift (cut 58 18 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_18_1 : cut 58 18 9 5 = true := vizMemCalc_run_58_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_18_2 : PLift (rest 58 18 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_18_2 : rest 58 18 14 = true := vizMemCalc_run_58_18_2.down
theorem row_58_18 : Rows 58 18 19 := single (bind run_58_18_0 (bind run_58_18_1 run_58_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_108_0 : PLift (rest 58 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_108_0 : rest 58 108 0 = true := vizMemCalc_run_58_108_0.down
theorem row_58_108 : Rows 58 108 109 := single run_58_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_118_0 : PLift (cut 59 118 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_118_0 : cut 59 118 0 11 = true := vizMemCalc_run_59_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_118_1 : PLift (rest 59 118 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_118_1 : rest 59 118 11 = true := vizMemCalc_run_59_118_1.down
theorem row_59_118 : Rows 59 118 119 := single (bind run_59_118_0 run_59_118_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_80_0 : PLift (cut 69 80 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_80_0 : cut 69 80 0 8 = true := vizMemCalc_run_69_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_80_1 : PLift (cut 69 80 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_80_1 : cut 69 80 8 4 = true := vizMemCalc_run_69_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_80_2 : PLift (cut 69 80 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_80_2 : cut 69 80 12 3 = true := vizMemCalc_run_69_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_80_3 : PLift (cut 69 80 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_80_3 : cut 69 80 15 7 = true := vizMemCalc_run_69_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_80_4 : PLift (rest 69 80 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_80_4 : rest 69 80 22 = true := vizMemCalc_run_69_80_4.down
theorem row_69_80 : Rows 69 80 81 := single (bind run_69_80_0 (bind run_69_80_1 (bind run_69_80_2 (bind run_69_80_3 run_69_80_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_22_0 : PLift (rest 71 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_22_0 : rest 71 22 0 = true := vizMemCalc_run_71_22_0.down
theorem row_71_22 : Rows 71 22 23 := single run_71_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_0 : PLift (cut 72 47 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_47_0 : cut 72 47 0 11 = true := vizMemCalc_run_72_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_1 : PLift (cut 72 47 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_47_1 : cut 72 47 11 4 = true := vizMemCalc_run_72_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_2 : PLift (cut 72 47 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_47_2 : cut 72 47 15 2 = true := vizMemCalc_run_72_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_3 : PLift (cut 72 47 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_47_3 : cut 72 47 17 5 = true := vizMemCalc_run_72_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_4 : PLift (cut 72 47 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_47_4 : cut 72 47 22 1 = true := vizMemCalc_run_72_47_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_5 : PLift (cut 72 47 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_47_5 : cut 72 47 23 8 = true := vizMemCalc_run_72_47_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_6 : PLift (cut 72 47 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_47_6 : cut 72 47 31 4 = true := vizMemCalc_run_72_47_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_47_7 : PLift (rest 72 47 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_47_7 : rest 72 47 35 = true := vizMemCalc_run_72_47_7.down
theorem row_72_47 : Rows 72 47 48 := single (bind run_72_47_0 (bind run_72_47_1 (bind run_72_47_2 (bind run_72_47_3 (bind run_72_47_4 (bind run_72_47_5 (bind run_72_47_6 run_72_47_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_56_0 : PLift (cut 72 56 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_56_0 : cut 72 56 0 17 = true := vizMemCalc_run_72_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_56_1 : PLift (cut 72 56 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_56_1 : cut 72 56 17 10 = true := vizMemCalc_run_72_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_56_2 : PLift (cut 72 56 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_56_2 : cut 72 56 27 4 = true := vizMemCalc_run_72_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_56_3 : PLift (cut 72 56 31 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_56_3 : cut 72 56 31 10 = true := vizMemCalc_run_72_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_56_4 : PLift (rest 72 56 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_56_4 : rest 72 56 41 = true := vizMemCalc_run_72_56_4.down
theorem row_72_56 : Rows 72 56 57 := single (bind run_72_56_0 (bind run_72_56_1 (bind run_72_56_2 (bind run_72_56_3 run_72_56_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_43_0 : PLift (cut 73 43 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_43_0 : cut 73 43 0 7 = true := vizMemCalc_run_73_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_43_1 : PLift (cut 73 43 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_43_1 : cut 73 43 7 7 = true := vizMemCalc_run_73_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_43_2 : PLift (cut 73 43 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_43_2 : cut 73 43 14 7 = true := vizMemCalc_run_73_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_43_3 : PLift (cut 73 43 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_43_3 : cut 73 43 21 6 = true := vizMemCalc_run_73_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_43_4 : PLift (cut 73 43 27 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_43_4 : cut 73 43 27 6 = true := vizMemCalc_run_73_43_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_43_5 : PLift (rest 73 43 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_43_5 : rest 73 43 33 = true := vizMemCalc_run_73_43_5.down
theorem row_73_43 : Rows 73 43 44 := single (bind run_73_43_0 (bind run_73_43_1 (bind run_73_43_2 (bind run_73_43_3 (bind run_73_43_4 run_73_43_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_75_0 : PLift (cut 73 75 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_75_0 : cut 73 75 0 11 = true := vizMemCalc_run_73_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_75_1 : PLift (cut 73 75 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_75_1 : cut 73 75 11 9 = true := vizMemCalc_run_73_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_75_2 : PLift (rest 73 75 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_75_2 : rest 73 75 20 = true := vizMemCalc_run_73_75_2.down
theorem row_73_75 : Rows 73 75 76 := single (bind run_73_75_0 (bind run_73_75_1 run_73_75_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_81_0 : PLift (cut 73 81 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_81_0 : cut 73 81 0 18 = true := vizMemCalc_run_73_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_81_1 : PLift (rest 73 81 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_81_1 : rest 73 81 18 = true := vizMemCalc_run_73_81_1.down
theorem row_73_81 : Rows 73 81 82 := single (bind run_73_81_0 run_73_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_112_0 : PLift (rest 73 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_112_0 : rest 73 112 0 = true := vizMemCalc_run_73_112_0.down
theorem row_73_112 : Rows 73 112 113 := single run_73_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_15_0 : PLift (rest 74 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_15_0 : rest 74 15 0 = true := vizMemCalc_run_74_15_0.down
theorem row_74_15 : Rows 74 15 16 := single run_74_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_40_0 : PLift (cut 75 40 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_40_0 : cut 75 40 0 33 = true := vizMemCalc_run_75_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_40_1 : PLift (rest 75 40 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_40_1 : rest 75 40 33 = true := vizMemCalc_run_75_40_1.down
theorem row_75_40 : Rows 75 40 41 := single (bind run_75_40_0 run_75_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_110_0 : PLift (cut 75 110 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_110_0 : cut 75 110 0 5 = true := vizMemCalc_run_75_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_110_1 : PLift (cut 75 110 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_110_1 : cut 75 110 5 3 = true := vizMemCalc_run_75_110_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_110_2 : PLift (rest 75 110 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_110_2 : rest 75 110 8 = true := vizMemCalc_run_75_110_2.down
theorem row_75_110 : Rows 75 110 111 := single (bind run_75_110_0 (bind run_75_110_1 run_75_110_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_111_0 : PLift (rest 75 111 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_111_0 : rest 75 111 0 = true := vizMemCalc_run_75_111_0.down
theorem row_75_111 : Rows 75 111 112 := single run_75_111_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_39_0 : PLift (cut 80 39 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_39_0 : cut 80 39 0 14 = true := vizMemCalc_run_80_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_39_1 : PLift (cut 80 39 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_39_1 : cut 80 39 14 4 = true := vizMemCalc_run_80_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_39_2 : PLift (cut 80 39 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_39_2 : cut 80 39 18 4 = true := vizMemCalc_run_80_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_39_3 : PLift (rest 80 39 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_39_3 : rest 80 39 22 = true := vizMemCalc_run_80_39_3.down
theorem row_80_39 : Rows 80 39 40 := single (bind run_80_39_0 (bind run_80_39_1 (bind run_80_39_2 run_80_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_65_0 : PLift (rest 80 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_65_0 : rest 80 65 0 = true := vizMemCalc_run_80_65_0.down
theorem row_80_65 : Rows 80 65 66 := single run_80_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_86_0 : PLift (cut 80 86 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_86_0 : cut 80 86 0 9 = true := vizMemCalc_run_80_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_86_1 : PLift (cut 80 86 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_86_1 : cut 80 86 9 10 = true := vizMemCalc_run_80_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_86_2 : PLift (rest 80 86 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_86_2 : rest 80 86 19 = true := vizMemCalc_run_80_86_2.down
theorem row_80_86 : Rows 80 86 87 := single (bind run_80_86_0 (bind run_80_86_1 run_80_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_101_0 : PLift (rest 80 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_101_0 : rest 80 101 0 = true := vizMemCalc_run_80_101_0.down
theorem row_80_101 : Rows 80 101 102 := single run_80_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_40_0 : PLift (cut 81 40 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_40_0 : cut 81 40 0 24 = true := vizMemCalc_run_81_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_40_1 : PLift (rest 81 40 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_40_1 : rest 81 40 24 = true := vizMemCalc_run_81_40_1.down
theorem row_81_40 : Rows 81 40 41 := single (bind run_81_40_0 run_81_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_32_0 : PLift (rest 85 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_32_0 : rest 85 32 0 = true := vizMemCalc_run_85_32_0.down
theorem row_85_32 : Rows 85 32 33 := single run_85_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_0_0 : PLift (cut 86 0 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_0_0 : cut 86 0 0 15 = true := vizMemCalc_run_86_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_0_1 : PLift (rest 86 0 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_0_1 : rest 86 0 15 = true := vizMemCalc_run_86_0_1.down
theorem row_86_0 : Rows 86 0 1 := single (bind run_86_0_0 run_86_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_62_0 : PLift (rest 86 62 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_62_0 : rest 86 62 0 = true := vizMemCalc_run_86_62_0.down
theorem row_86_62 : Rows 86 62 63 := single run_86_62_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_83_0 : PLift (cut 87 83 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_83_0 : cut 87 83 0 6 = true := vizMemCalc_run_87_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_83_1 : PLift (rest 87 83 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_83_1 : rest 87 83 6 = true := vizMemCalc_run_87_83_1.down
theorem row_87_83 : Rows 87 83 84 := single (bind run_87_83_0 run_87_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_84_0 : PLift (rest 87 84 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_84_0 : rest 87 84 0 = true := vizMemCalc_run_87_84_0.down
theorem row_87_84 : Rows 87 84 85 := single run_87_84_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_2_0 : PLift (rest 88 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_2_0 : rest 88 2 0 = true := vizMemCalc_run_88_2_0.down
theorem row_88_2 : Rows 88 2 3 := single run_88_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_4_0 : PLift (rest 88 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_4_0 : rest 88 4 0 = true := vizMemCalc_run_88_4_0.down
theorem row_88_4 : Rows 88 4 5 := single run_88_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_43_0 : PLift (cut 89 43 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_43_0 : cut 89 43 0 19 = true := vizMemCalc_run_89_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_43_1 : PLift (cut 89 43 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_43_1 : cut 89 43 19 2 = true := vizMemCalc_run_89_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_43_2 : PLift (cut 89 43 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_43_2 : cut 89 43 21 12 = true := vizMemCalc_run_89_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_43_3 : PLift (rest 89 43 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_43_3 : rest 89 43 33 = true := vizMemCalc_run_89_43_3.down
theorem row_89_43 : Rows 89 43 44 := single (bind run_89_43_0 (bind run_89_43_1 (bind run_89_43_2 run_89_43_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_73_0 : PLift (cut 89 73 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_73_0 : cut 89 73 0 10 = true := vizMemCalc_run_89_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_73_1 : PLift (rest 89 73 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_73_1 : rest 89 73 10 = true := vizMemCalc_run_89_73_1.down
theorem row_89_73 : Rows 89 73 74 := single (bind run_89_73_0 run_89_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_102 : PLift (many 90 102 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_90_102 : many 90 102 2 = true := vizMemCalc_run_90_102.down
theorem row_90_102 : Rows 90 102 104 := block run_90_102

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_9_0 : PLift (cut 98 9 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_9_0 : cut 98 9 0 11 = true := vizMemCalc_run_98_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_9_1 : PLift (cut 98 9 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_9_1 : cut 98 9 11 4 = true := vizMemCalc_run_98_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_9_2 : PLift (rest 98 9 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_9_2 : rest 98 9 15 = true := vizMemCalc_run_98_9_2.down
theorem row_98_9 : Rows 98 9 10 := single (bind run_98_9_0 (bind run_98_9_1 run_98_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_29_0 : PLift (cut 101 29 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_29_0 : cut 101 29 0 18 = true := vizMemCalc_run_101_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_29_1 : PLift (cut 101 29 18 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_29_1 : cut 101 29 18 12 = true := vizMemCalc_run_101_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_29_2 : PLift (rest 101 29 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_29_2 : rest 101 29 30 = true := vizMemCalc_run_101_29_2.down
theorem row_101_29 : Rows 101 29 30 := single (bind run_101_29_0 (bind run_101_29_1 run_101_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_44_0 : PLift (rest 101 44 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_44_0 : rest 101 44 0 = true := vizMemCalc_run_101_44_0.down
theorem row_101_44 : Rows 101 44 45 := single run_101_44_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_53_0 : PLift (cut 102 53 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_53_0 : cut 102 53 0 12 = true := vizMemCalc_run_102_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_53_1 : PLift (cut 102 53 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_53_1 : cut 102 53 12 12 = true := vizMemCalc_run_102_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_53_2 : PLift (rest 102 53 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_53_2 : rest 102 53 24 = true := vizMemCalc_run_102_53_2.down
theorem row_102_53 : Rows 102 53 54 := single (bind run_102_53_0 (bind run_102_53_1 run_102_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_45_0 : PLift (cut 103 45 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_45_0 : cut 103 45 0 20 = true := vizMemCalc_run_103_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_45_1 : PLift (rest 103 45 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_45_1 : rest 103 45 20 = true := vizMemCalc_run_103_45_1.down
theorem row_103_45 : Rows 103 45 46 := single (bind run_103_45_0 run_103_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_27_0 : PLift (cut 104 27 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_27_0 : cut 104 27 0 2 = true := vizMemCalc_run_104_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_27_1 : PLift (rest 104 27 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_27_1 : rest 104 27 2 = true := vizMemCalc_run_104_27_1.down
theorem row_104_27 : Rows 104 27 28 := single (bind run_104_27_0 run_104_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_24_0 : PLift (cut 105 24 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_24_0 : cut 105 24 0 23 = true := vizMemCalc_run_105_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_24_1 : PLift (cut 105 24 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_24_1 : cut 105 24 23 9 = true := vizMemCalc_run_105_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_24_2 : PLift (rest 105 24 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_24_2 : rest 105 24 32 = true := vizMemCalc_run_105_24_2.down
theorem row_105_24 : Rows 105 24 25 := single (bind run_105_24_0 (bind run_105_24_1 run_105_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_24 : PLift (many 107 24 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_24 : many 107 24 3 = true := vizMemCalc_run_107_24.down
theorem row_107_24 : Rows 107 24 27 := block run_107_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_108_0 : PLift (many 108 0 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_108_0 : many 108 0 8 = true := vizMemCalc_run_108_0.down
theorem row_108_0 : Rows 108 0 8 := block run_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_47_0 : PLift (cut 109 47 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_47_0 : cut 109 47 0 11 = true := vizMemCalc_run_109_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_47_1 : PLift (rest 109 47 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_47_1 : rest 109 47 11 = true := vizMemCalc_run_109_47_1.down
theorem row_109_47 : Rows 109 47 48 := single (bind run_109_47_0 run_109_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_61 : PLift (many 109 61 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_61 : many 109 61 2 = true := vizMemCalc_run_109_61.down
theorem row_109_61 : Rows 109 61 63 := block run_109_61

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_22 : PLift (many 113 22 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_22 : many 113 22 2 = true := vizMemCalc_run_113_22.down
theorem row_113_22 : Rows 113 22 24 := block run_113_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_40_0 : PLift (cut 119 40 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_40_0 : cut 119 40 0 19 = true := vizMemCalc_run_119_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_40_1 : PLift (cut 119 40 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_40_1 : cut 119 40 19 7 = true := vizMemCalc_run_119_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_40_2 : PLift (cut 119 40 26 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_40_2 : cut 119 40 26 12 = true := vizMemCalc_run_119_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_40_3 : PLift (rest 119 40 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_40_3 : rest 119 40 38 = true := vizMemCalc_run_119_40_3.down
theorem row_119_40 : Rows 119 40 41 := single (bind run_119_40_0 (bind run_119_40_1 (bind run_119_40_2 run_119_40_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_87_0 : PLift (cut 122 87 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_87_0 : cut 122 87 0 8 = true := vizMemCalc_run_122_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_87_1 : PLift (cut 122 87 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_87_1 : cut 122 87 8 6 = true := vizMemCalc_run_122_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_87_2 : PLift (rest 122 87 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_87_2 : rest 122 87 14 = true := vizMemCalc_run_122_87_2.down
theorem row_122_87 : Rows 122 87 88 := single (bind run_122_87_0 (bind run_122_87_1 run_122_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_0 : PLift (many 124 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_0 : many 124 0 3 = true := vizMemCalc_run_124_0.down
theorem row_124_0 : Rows 124 0 3 := block run_124_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_3 : PLift (many 124 3 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_3 : many 124 3 3 = true := vizMemCalc_run_124_3.down
theorem row_124_3 : Rows 124 3 6 := block run_124_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_13_0 : PLift (cut 124 13 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_13_0 : cut 124 13 0 6 = true := vizMemCalc_run_124_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_13_1 : PLift (rest 124 13 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_13_1 : rest 124 13 6 = true := vizMemCalc_run_124_13_1.down
theorem row_124_13 : Rows 124 13 14 := single (bind run_124_13_0 run_124_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_12_0 : PLift (cut 125 12 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_12_0 : cut 125 12 0 9 = true := vizMemCalc_run_125_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_12_1 : PLift (rest 125 12 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_12_1 : rest 125 12 9 = true := vizMemCalc_run_125_12_1.down
theorem row_125_12 : Rows 125 12 13 := single (bind run_125_12_0 run_125_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_32_0 : PLift (cut 125 32 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_32_0 : cut 125 32 0 18 = true := vizMemCalc_run_125_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_32_1 : PLift (rest 125 32 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_32_1 : rest 125 32 18 = true := vizMemCalc_run_125_32_1.down
theorem row_125_32 : Rows 125 32 33 := single (bind run_125_32_0 run_125_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_90_0 : PLift (rest 125 90 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_90_0 : rest 125 90 0 = true := vizMemCalc_run_125_90_0.down
theorem row_125_90 : Rows 125 90 91 := single run_125_90_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_106_0 : PLift (cut 125 106 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_106_0 : cut 125 106 0 7 = true := vizMemCalc_run_125_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_106_1 : PLift (rest 125 106 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_106_1 : rest 125 106 7 = true := vizMemCalc_run_125_106_1.down
theorem row_125_106 : Rows 125 106 107 := single (bind run_125_106_0 run_125_106_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_39_0 : PLift (cut 127 39 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_39_0 : cut 127 39 0 9 = true := vizMemCalc_run_127_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_39_1 : PLift (cut 127 39 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_39_1 : cut 127 39 9 2 = true := vizMemCalc_run_127_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_39_2 : PLift (cut 127 39 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_39_2 : cut 127 39 11 11 = true := vizMemCalc_run_127_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_39_3 : PLift (rest 127 39 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_39_3 : rest 127 39 22 = true := vizMemCalc_run_127_39_3.down
theorem row_127_39 : Rows 127 39 40 := single (bind run_127_39_0 (bind run_127_39_1 (bind run_127_39_2 run_127_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_40_0 : PLift (cut 127 40 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_40_0 : cut 127 40 0 7 = true := vizMemCalc_run_127_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_40_1 : PLift (cut 127 40 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_40_1 : cut 127 40 7 4 = true := vizMemCalc_run_127_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_40_2 : PLift (cut 127 40 11 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_40_2 : cut 127 40 11 1 = true := vizMemCalc_run_127_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_40_3 : PLift (rest 127 40 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_40_3 : rest 127 40 12 = true := vizMemCalc_run_127_40_3.down
theorem row_127_40 : Rows 127 40 41 := single (bind run_127_40_0 (bind run_127_40_1 (bind run_127_40_2 run_127_40_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_54_0 : PLift (cut 127 54 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_54_0 : cut 127 54 0 17 = true := vizMemCalc_run_127_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_54_1 : PLift (rest 127 54 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_54_1 : rest 127 54 17 = true := vizMemCalc_run_127_54_1.down
theorem row_127_54 : Rows 127 54 55 := single (bind run_127_54_0 run_127_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_83 : PLift (many 127 83 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_83 : many 127 83 11 = true := vizMemCalc_run_127_83.down
theorem row_127_83 : Rows 127 83 94 := block run_127_83

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_37_0 : PLift (rest 128 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_37_0 : rest 128 37 0 = true := vizMemCalc_run_128_37_0.down
theorem row_128_37 : Rows 128 37 38 := single run_128_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_54_0 : PLift (cut 128 54 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_54_0 : cut 128 54 0 2 = true := vizMemCalc_run_128_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_54_1 : PLift (cut 128 54 2 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_54_1 : cut 128 54 2 1 = true := vizMemCalc_run_128_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_54_2 : PLift (rest 128 54 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_54_2 : rest 128 54 3 = true := vizMemCalc_run_128_54_2.down
theorem row_128_54 : Rows 128 54 55 := single (bind run_128_54_0 (bind run_128_54_1 run_128_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_61_0 : PLift (cut 128 61 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_61_0 : cut 128 61 0 10 = true := vizMemCalc_run_128_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_61_1 : PLift (rest 128 61 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_61_1 : rest 128 61 10 = true := vizMemCalc_run_128_61_1.down
theorem row_128_61 : Rows 128 61 62 := single (bind run_128_61_0 run_128_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_74_0 : PLift (cut 129 74 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_74_0 : cut 129 74 0 6 = true := vizMemCalc_run_129_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_74_1 : PLift (cut 129 74 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_74_1 : cut 129 74 6 3 = true := vizMemCalc_run_129_74_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_74_2 : PLift (cut 129 74 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_74_2 : cut 129 74 9 1 = true := vizMemCalc_run_129_74_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_74_3 : PLift (cut 129 74 10 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_74_3 : cut 129 74 10 1 = true := vizMemCalc_run_129_74_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_74_4 : PLift (rest 129 74 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_74_4 : rest 129 74 11 = true := vizMemCalc_run_129_74_4.down
theorem row_129_74 : Rows 129 74 75 := single (bind run_129_74_0 (bind run_129_74_1 (bind run_129_74_2 (bind run_129_74_3 run_129_74_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_79_0 : PLift (cut 129 79 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_79_0 : cut 129 79 0 10 = true := vizMemCalc_run_129_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_79_1 : PLift (cut 129 79 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_79_1 : cut 129 79 10 9 = true := vizMemCalc_run_129_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_79_2 : PLift (cut 129 79 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_79_2 : cut 129 79 19 7 = true := vizMemCalc_run_129_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_79_3 : PLift (rest 129 79 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_79_3 : rest 129 79 26 = true := vizMemCalc_run_129_79_3.down
theorem row_129_79 : Rows 129 79 80 := single (bind run_129_79_0 (bind run_129_79_1 (bind run_129_79_2 run_129_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_91_0 : PLift (cut 129 91 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_91_0 : cut 129 91 0 8 = true := vizMemCalc_run_129_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_91_1 : PLift (cut 129 91 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_91_1 : cut 129 91 8 3 = true := vizMemCalc_run_129_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_91_2 : PLift (cut 129 91 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_91_2 : cut 129 91 11 7 = true := vizMemCalc_run_129_91_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_91_3 : PLift (cut 129 91 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_91_3 : cut 129 91 18 4 = true := vizMemCalc_run_129_91_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_91_4 : PLift (cut 129 91 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_91_4 : cut 129 91 22 5 = true := vizMemCalc_run_129_91_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_91_5 : PLift (rest 129 91 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_91_5 : rest 129 91 27 = true := vizMemCalc_run_129_91_5.down
theorem row_129_91 : Rows 129 91 92 := single (bind run_129_91_0 (bind run_129_91_1 (bind run_129_91_2 (bind run_129_91_3 (bind run_129_91_4 run_129_91_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_106_0 : PLift (cut 129 106 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_106_0 : cut 129 106 0 9 = true := vizMemCalc_run_129_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_106_1 : PLift (rest 129 106 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_106_1 : rest 129 106 9 = true := vizMemCalc_run_129_106_1.down
theorem row_129_106 : Rows 129 106 107 := single (bind run_129_106_0 run_129_106_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_5_0 : PLift (rest 130 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_5_0 : rest 130 5 0 = true := vizMemCalc_run_130_5_0.down
theorem row_130_5 : Rows 130 5 6 := single run_130_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_18 : PLift (many 130 18 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_130_18 : many 130 18 3 = true := vizMemCalc_run_130_18.down
theorem row_130_18 : Rows 130 18 21 := block run_130_18


end KTen.SupportBatch
