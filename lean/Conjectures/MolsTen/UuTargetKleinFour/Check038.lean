import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_1_0 : PLift (rest 27 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_1_0 : rest 27 1 0 = true := vizMemCalc_run_27_1_0.down
theorem row_27_1 : Rows 27 1 2 := single run_27_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_26_0 : PLift (rest 28 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_26_0 : rest 28 26 0 = true := vizMemCalc_run_28_26_0.down
theorem row_28_26 : Rows 28 26 27 := single run_28_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_30 : PLift (many 28 30 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_30 : many 28 30 2 = true := vizMemCalc_run_28_30.down
theorem row_28_30 : Rows 28 30 32 := block run_28_30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_40 : PLift (many 36 40 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_40 : many 36 40 2 = true := vizMemCalc_run_36_40.down
theorem row_36_40 : Rows 36 40 42 := block run_36_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_33_0 : PLift (cut 47 33 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_33_0 : cut 47 33 0 24 = true := vizMemCalc_run_47_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_33_1 : PLift (rest 47 33 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_33_1 : rest 47 33 24 = true := vizMemCalc_run_47_33_1.down
theorem row_47_33 : Rows 47 33 34 := single (bind run_47_33_0 run_47_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_93 : PLift (many 47 93 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_93 : many 47 93 2 = true := vizMemCalc_run_47_93.down
theorem row_47_93 : Rows 47 93 95 := block run_47_93

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_101_0 : PLift (rest 47 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_101_0 : rest 47 101 0 = true := vizMemCalc_run_47_101_0.down
theorem row_47_101 : Rows 47 101 102 := single run_47_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_40_0 : PLift (cut 48 40 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_40_0 : cut 48 40 0 24 = true := vizMemCalc_run_48_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_40_1 : PLift (rest 48 40 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_40_1 : rest 48 40 24 = true := vizMemCalc_run_48_40_1.down
theorem row_48_40 : Rows 48 40 41 := single (bind run_48_40_0 run_48_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_88_0 : PLift (cut 48 88 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_88_0 : cut 48 88 0 6 = true := vizMemCalc_run_48_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_88_1 : PLift (cut 48 88 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_88_1 : cut 48 88 6 7 = true := vizMemCalc_run_48_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_88_2 : PLift (cut 48 88 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_88_2 : cut 48 88 13 6 = true := vizMemCalc_run_48_88_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_88_3 : PLift (rest 48 88 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_88_3 : rest 48 88 19 = true := vizMemCalc_run_48_88_3.down
theorem row_48_88 : Rows 48 88 89 := single (bind run_48_88_0 (bind run_48_88_1 (bind run_48_88_2 run_48_88_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_26_0 : PLift (cut 49 26 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_26_0 : cut 49 26 0 19 = true := vizMemCalc_run_49_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_26_1 : PLift (cut 49 26 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_26_1 : cut 49 26 19 9 = true := vizMemCalc_run_49_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_26_2 : PLift (rest 49 26 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_26_2 : rest 49 26 28 = true := vizMemCalc_run_49_26_2.down
theorem row_49_26 : Rows 49 26 27 := single (bind run_49_26_0 (bind run_49_26_1 run_49_26_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_31_0 : PLift (cut 49 31 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_31_0 : cut 49 31 0 10 = true := vizMemCalc_run_49_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_31_1 : PLift (cut 49 31 10 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_31_1 : cut 49 31 10 14 = true := vizMemCalc_run_49_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_31_2 : PLift (cut 49 31 24 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_31_2 : cut 49 31 24 12 = true := vizMemCalc_run_49_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_31_3 : PLift (rest 49 31 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_31_3 : rest 49 31 36 = true := vizMemCalc_run_49_31_3.down
theorem row_49_31 : Rows 49 31 32 := single (bind run_49_31_0 (bind run_49_31_1 (bind run_49_31_2 run_49_31_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_36_0 : PLift (cut 49 36 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_36_0 : cut 49 36 0 10 = true := vizMemCalc_run_49_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_36_1 : PLift (cut 49 36 10 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_36_1 : cut 49 36 10 26 = true := vizMemCalc_run_49_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_36_2 : PLift (rest 49 36 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_36_2 : rest 49 36 36 = true := vizMemCalc_run_49_36_2.down
theorem row_49_36 : Rows 49 36 37 := single (bind run_49_36_0 (bind run_49_36_1 run_49_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_22_0 : PLift (rest 50 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_22_0 : rest 50 22 0 = true := vizMemCalc_run_50_22_0.down
theorem row_50_22 : Rows 50 22 23 := single run_50_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_86_0 : PLift (cut 50 86 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_86_0 : cut 50 86 0 7 = true := vizMemCalc_run_50_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_86_1 : PLift (cut 50 86 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_86_1 : cut 50 86 7 5 = true := vizMemCalc_run_50_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_86_2 : PLift (cut 50 86 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_86_2 : cut 50 86 12 3 = true := vizMemCalc_run_50_86_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_86_3 : PLift (cut 50 86 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_86_3 : cut 50 86 15 2 = true := vizMemCalc_run_50_86_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_86_4 : PLift (cut 50 86 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_86_4 : cut 50 86 17 2 = true := vizMemCalc_run_50_86_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_86_5 : PLift (cut 50 86 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_86_5 : cut 50 86 19 4 = true := vizMemCalc_run_50_86_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_86_6 : PLift (rest 50 86 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_86_6 : rest 50 86 23 = true := vizMemCalc_run_50_86_6.down
theorem row_50_86 : Rows 50 86 87 := single (bind run_50_86_0 (bind run_50_86_1 (bind run_50_86_2 (bind run_50_86_3 (bind run_50_86_4 (bind run_50_86_5 run_50_86_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_91_0 : PLift (cut 50 91 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_91_0 : cut 50 91 0 11 = true := vizMemCalc_run_50_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_91_1 : PLift (cut 50 91 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_91_1 : cut 50 91 11 5 = true := vizMemCalc_run_50_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_91_2 : PLift (cut 50 91 16 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_91_2 : cut 50 91 16 9 = true := vizMemCalc_run_50_91_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_91_3 : PLift (rest 50 91 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_91_3 : rest 50 91 25 = true := vizMemCalc_run_50_91_3.down
theorem row_50_91 : Rows 50 91 92 := single (bind run_50_91_0 (bind run_50_91_1 (bind run_50_91_2 run_50_91_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_27_0 : PLift (rest 54 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_27_0 : rest 54 27 0 = true := vizMemCalc_run_54_27_0.down
theorem row_54_27 : Rows 54 27 28 := single run_54_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_44_0 : PLift (cut 54 44 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_44_0 : cut 54 44 0 12 = true := vizMemCalc_run_54_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_44_1 : PLift (cut 54 44 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_44_1 : cut 54 44 12 8 = true := vizMemCalc_run_54_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_44_2 : PLift (cut 54 44 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_44_2 : cut 54 44 20 9 = true := vizMemCalc_run_54_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_44_3 : PLift (rest 54 44 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_44_3 : rest 54 44 29 = true := vizMemCalc_run_54_44_3.down
theorem row_54_44 : Rows 54 44 45 := single (bind run_54_44_0 (bind run_54_44_1 (bind run_54_44_2 run_54_44_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_56_0 : PLift (cut 54 56 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_56_0 : cut 54 56 0 9 = true := vizMemCalc_run_54_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_56_1 : PLift (cut 54 56 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_56_1 : cut 54 56 9 4 = true := vizMemCalc_run_54_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_56_2 : PLift (cut 54 56 13 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_56_2 : cut 54 56 13 1 = true := vizMemCalc_run_54_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_56_3 : PLift (cut 54 56 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_56_3 : cut 54 56 14 4 = true := vizMemCalc_run_54_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_56_4 : PLift (cut 54 56 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_56_4 : cut 54 56 18 3 = true := vizMemCalc_run_54_56_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_56_5 : PLift (cut 54 56 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_56_5 : cut 54 56 21 9 = true := vizMemCalc_run_54_56_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_56_6 : PLift (rest 54 56 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_56_6 : rest 54 56 30 = true := vizMemCalc_run_54_56_6.down
theorem row_54_56 : Rows 54 56 57 := single (bind run_54_56_0 (bind run_54_56_1 (bind run_54_56_2 (bind run_54_56_3 (bind run_54_56_4 (bind run_54_56_5 run_54_56_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_50_0 : PLift (cut 58 50 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_50_0 : cut 58 50 0 22 = true := vizMemCalc_run_58_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_50_1 : PLift (rest 58 50 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_50_1 : rest 58 50 22 = true := vizMemCalc_run_58_50_1.down
theorem row_58_50 : Rows 58 50 51 := single (bind run_58_50_0 run_58_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_78_0 : PLift (cut 58 78 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_78_0 : cut 58 78 0 9 = true := vizMemCalc_run_58_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_78_1 : PLift (cut 58 78 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_78_1 : cut 58 78 9 7 = true := vizMemCalc_run_58_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_78_2 : PLift (cut 58 78 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_78_2 : cut 58 78 16 7 = true := vizMemCalc_run_58_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_78_3 : PLift (cut 58 78 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_78_3 : cut 58 78 23 5 = true := vizMemCalc_run_58_78_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_78_4 : PLift (rest 58 78 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_78_4 : rest 58 78 28 = true := vizMemCalc_run_58_78_4.down
theorem row_58_78 : Rows 58 78 79 := single (bind run_58_78_0 (bind run_58_78_1 (bind run_58_78_2 (bind run_58_78_3 run_58_78_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_19_0 : PLift (rest 59 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_19_0 : rest 59 19 0 = true := vizMemCalc_run_59_19_0.down
theorem row_59_19 : Rows 59 19 20 := single run_59_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_69_0 : PLift (cut 59 69 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_69_0 : cut 59 69 0 18 = true := vizMemCalc_run_59_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_69_1 : PLift (rest 59 69 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_69_1 : rest 59 69 18 = true := vizMemCalc_run_59_69_1.down
theorem row_59_69 : Rows 59 69 70 := single (bind run_59_69_0 run_59_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_79_0 : PLift (cut 59 79 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_79_0 : cut 59 79 0 9 = true := vizMemCalc_run_59_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_79_1 : PLift (cut 59 79 9 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_79_1 : cut 59 79 9 11 = true := vizMemCalc_run_59_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_79_2 : PLift (rest 59 79 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_79_2 : rest 59 79 20 = true := vizMemCalc_run_59_79_2.down
theorem row_59_79 : Rows 59 79 80 := single (bind run_59_79_0 (bind run_59_79_1 run_59_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_8 : PLift (many 61 8 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_8 : many 61 8 8 = true := vizMemCalc_run_61_8.down
theorem row_61_8 : Rows 61 8 16 := block run_61_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_34 : PLift (many 61 34 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_34 : many 61 34 2 = true := vizMemCalc_run_61_34.down
theorem row_61_34 : Rows 61 34 36 := block run_61_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_41_0 : PLift (rest 63 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_41_0 : rest 63 41 0 = true := vizMemCalc_run_63_41_0.down
theorem row_63_41 : Rows 63 41 42 := single run_63_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_4_0 : PLift (rest 66 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_4_0 : rest 66 4 0 = true := vizMemCalc_run_66_4_0.down
theorem row_66_4 : Rows 66 4 5 := single run_66_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_2_0 : PLift (rest 67 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_2_0 : rest 67 2 0 = true := vizMemCalc_run_67_2_0.down
theorem row_67_2 : Rows 67 2 3 := single run_67_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_46_0 : PLift (cut 69 46 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_46_0 : cut 69 46 0 22 = true := vizMemCalc_run_69_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_46_1 : PLift (rest 69 46 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_46_1 : rest 69 46 22 = true := vizMemCalc_run_69_46_1.down
theorem row_69_46 : Rows 69 46 47 := single (bind run_69_46_0 run_69_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_100_0 : PLift (rest 70 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_100_0 : rest 70 100 0 = true := vizMemCalc_run_70_100_0.down
theorem row_70_100 : Rows 70 100 101 := single run_70_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_17_0 : PLift (rest 71 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_17_0 : rest 71 17 0 = true := vizMemCalc_run_71_17_0.down
theorem row_71_17 : Rows 71 17 18 := single run_71_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_71_0 : PLift (rest 71 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_71_0 : rest 71 71 0 = true := vizMemCalc_run_71_71_0.down
theorem row_71_71 : Rows 71 71 72 := single run_71_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_88_0 : PLift (rest 73 88 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_88_0 : rest 73 88 0 = true := vizMemCalc_run_73_88_0.down
theorem row_73_88 : Rows 73 88 89 := single run_73_88_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_92_0 : PLift (cut 74 92 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_92_0 : cut 74 92 0 9 = true := vizMemCalc_run_74_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_92_1 : PLift (cut 74 92 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_92_1 : cut 74 92 9 2 = true := vizMemCalc_run_74_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_92_2 : PLift (cut 74 92 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_92_2 : cut 74 92 11 4 = true := vizMemCalc_run_74_92_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_92_3 : PLift (rest 74 92 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_92_3 : rest 74 92 15 = true := vizMemCalc_run_74_92_3.down
theorem row_74_92 : Rows 74 92 93 := single (bind run_74_92_0 (bind run_74_92_1 (bind run_74_92_2 run_74_92_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_94_0 : PLift (cut 74 94 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_94_0 : cut 74 94 0 3 = true := vizMemCalc_run_74_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_94_1 : PLift (cut 74 94 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_94_1 : cut 74 94 3 6 = true := vizMemCalc_run_74_94_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_94_2 : PLift (cut 74 94 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_94_2 : cut 74 94 9 6 = true := vizMemCalc_run_74_94_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_94_3 : PLift (rest 74 94 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_94_3 : rest 74 94 15 = true := vizMemCalc_run_74_94_3.down
theorem row_74_94 : Rows 74 94 95 := single (bind run_74_94_0 (bind run_74_94_1 (bind run_74_94_2 run_74_94_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_94 : PLift (many 75 94 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_94 : many 75 94 4 = true := vizMemCalc_run_75_94.down
theorem row_75_94 : Rows 75 94 98 := block run_75_94

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_118 : PLift (many 75 118 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_118 : many 75 118 2 = true := vizMemCalc_run_75_118.down
theorem row_75_118 : Rows 75 118 120 := block run_75_118

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_97_0 : PLift (cut 76 97 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_97_0 : cut 76 97 0 7 = true := vizMemCalc_run_76_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_97_1 : PLift (cut 76 97 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_97_1 : cut 76 97 7 4 = true := vizMemCalc_run_76_97_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_97_2 : PLift (cut 76 97 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_97_2 : cut 76 97 11 7 = true := vizMemCalc_run_76_97_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_97_3 : PLift (cut 76 97 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_97_3 : cut 76 97 18 6 = true := vizMemCalc_run_76_97_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_97_4 : PLift (rest 76 97 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_97_4 : rest 76 97 24 = true := vizMemCalc_run_76_97_4.down
theorem row_76_97 : Rows 76 97 98 := single (bind run_76_97_0 (bind run_76_97_1 (bind run_76_97_2 (bind run_76_97_3 run_76_97_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_15_0 : PLift (rest 79 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_15_0 : rest 79 15 0 = true := vizMemCalc_run_79_15_0.down
theorem row_79_15 : Rows 79 15 16 := single run_79_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_78_0 : PLift (cut 81 78 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_78_0 : cut 81 78 0 2 = true := vizMemCalc_run_81_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_78_1 : PLift (cut 81 78 2 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_78_1 : cut 81 78 2 1 = true := vizMemCalc_run_81_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_78_2 : PLift (cut 81 78 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_78_2 : cut 81 78 3 6 = true := vizMemCalc_run_81_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_78_3 : PLift (rest 81 78 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_78_3 : rest 81 78 9 = true := vizMemCalc_run_81_78_3.down
theorem row_81_78 : Rows 81 78 79 := single (bind run_81_78_0 (bind run_81_78_1 (bind run_81_78_2 run_81_78_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_52_0 : PLift (cut 82 52 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_52_0 : cut 82 52 0 24 = true := vizMemCalc_run_82_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_52_1 : PLift (cut 82 52 24 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_52_1 : cut 82 52 24 9 = true := vizMemCalc_run_82_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_52_2 : PLift (rest 82 52 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_52_2 : rest 82 52 33 = true := vizMemCalc_run_82_52_2.down
theorem row_82_52 : Rows 82 52 53 := single (bind run_82_52_0 (bind run_82_52_1 run_82_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_79_0 : PLift (cut 82 79 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_79_0 : cut 82 79 0 8 = true := vizMemCalc_run_82_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_79_1 : PLift (cut 82 79 8 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_79_1 : cut 82 79 8 8 = true := vizMemCalc_run_82_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_79_2 : PLift (rest 82 79 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_79_2 : rest 82 79 16 = true := vizMemCalc_run_82_79_2.down
theorem row_82_79 : Rows 82 79 80 := single (bind run_82_79_0 (bind run_82_79_1 run_82_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_31_0 : PLift (cut 86 31 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_31_0 : cut 86 31 0 19 = true := vizMemCalc_run_86_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_31_1 : PLift (rest 86 31 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_31_1 : rest 86 31 19 = true := vizMemCalc_run_86_31_1.down
theorem row_86_31 : Rows 86 31 32 := single (bind run_86_31_0 run_86_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_37_0 : PLift (cut 86 37 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_37_0 : cut 86 37 0 19 = true := vizMemCalc_run_86_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_37_1 : PLift (rest 86 37 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_37_1 : rest 86 37 19 = true := vizMemCalc_run_86_37_1.down
theorem row_86_37 : Rows 86 37 38 := single (bind run_86_37_0 run_86_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_90_0 : PLift (cut 88 90 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_90_0 : cut 88 90 0 20 = true := vizMemCalc_run_88_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_90_1 : PLift (rest 88 90 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_90_1 : rest 88 90 20 = true := vizMemCalc_run_88_90_1.down
theorem row_88_90 : Rows 88 90 91 := single (bind run_88_90_0 run_88_90_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_106_0 : PLift (cut 88 106 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_106_0 : cut 88 106 0 9 = true := vizMemCalc_run_88_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_106_1 : PLift (rest 88 106 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_106_1 : rest 88 106 9 = true := vizMemCalc_run_88_106_1.down
theorem row_88_106 : Rows 88 106 107 := single (bind run_88_106_0 run_88_106_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_121_0 : PLift (cut 88 121 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_121_0 : cut 88 121 0 11 = true := vizMemCalc_run_88_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_121_1 : PLift (rest 88 121 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_121_1 : rest 88 121 11 = true := vizMemCalc_run_88_121_1.down
theorem row_88_121 : Rows 88 121 122 := single (bind run_88_121_0 run_88_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_103_0 : PLift (cut 89 103 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_103_0 : cut 89 103 0 10 = true := vizMemCalc_run_89_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_103_1 : PLift (rest 89 103 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_103_1 : rest 89 103 10 = true := vizMemCalc_run_89_103_1.down
theorem row_89_103 : Rows 89 103 104 := single (bind run_89_103_0 run_89_103_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_22_0 : PLift (cut 90 22 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_22_0 : cut 90 22 0 21 = true := vizMemCalc_run_90_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_22_1 : PLift (cut 90 22 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_22_1 : cut 90 22 21 8 = true := vizMemCalc_run_90_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_22_2 : PLift (cut 90 22 29 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_22_2 : cut 90 22 29 4 = true := vizMemCalc_run_90_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_22_3 : PLift (cut 90 22 33 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_22_3 : cut 90 22 33 4 = true := vizMemCalc_run_90_22_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_22_4 : PLift (rest 90 22 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_22_4 : rest 90 22 37 = true := vizMemCalc_run_90_22_4.down
theorem row_90_22 : Rows 90 22 23 := single (bind run_90_22_0 (bind run_90_22_1 (bind run_90_22_2 (bind run_90_22_3 run_90_22_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_110_0 : PLift (rest 90 110 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_110_0 : rest 90 110 0 = true := vizMemCalc_run_90_110_0.down
theorem row_90_110 : Rows 90 110 111 := single run_90_110_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_116_0 : PLift (cut 90 116 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_116_0 : cut 90 116 0 8 = true := vizMemCalc_run_90_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_116_1 : PLift (rest 90 116 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_116_1 : rest 90 116 8 = true := vizMemCalc_run_90_116_1.down
theorem row_90_116 : Rows 90 116 117 := single (bind run_90_116_0 run_90_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_19 : PLift (many 93 19 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_93_19 : many 93 19 6 = true := vizMemCalc_run_93_19.down
theorem row_93_19 : Rows 93 19 25 := block run_93_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_27_0 : PLift (cut 97 27 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_27_0 : cut 97 27 0 21 = true := vizMemCalc_run_97_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_27_1 : PLift (rest 97 27 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_27_1 : rest 97 27 21 = true := vizMemCalc_run_97_27_1.down
theorem row_97_27 : Rows 97 27 28 := single (bind run_97_27_0 run_97_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_41_0 : PLift (cut 97 41 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_41_0 : cut 97 41 0 16 = true := vizMemCalc_run_97_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_41_1 : PLift (cut 97 41 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_41_1 : cut 97 41 16 7 = true := vizMemCalc_run_97_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_41_2 : PLift (rest 97 41 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_41_2 : rest 97 41 23 = true := vizMemCalc_run_97_41_2.down
theorem row_97_41 : Rows 97 41 42 := single (bind run_97_41_0 (bind run_97_41_1 run_97_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_0 : PLift (cut 97 44 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_0 : cut 97 44 0 5 = true := vizMemCalc_run_97_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_1 : PLift (cut 97 44 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_1 : cut 97 44 5 6 = true := vizMemCalc_run_97_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_2 : PLift (cut 97 44 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_2 : cut 97 44 11 4 = true := vizMemCalc_run_97_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_3 : PLift (cut 97 44 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_3 : cut 97 44 15 5 = true := vizMemCalc_run_97_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_4 : PLift (cut 97 44 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_4 : cut 97 44 20 2 = true := vizMemCalc_run_97_44_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_5 : PLift (cut 97 44 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_5 : cut 97 44 22 4 = true := vizMemCalc_run_97_44_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_6 : PLift (cut 97 44 26 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_6 : cut 97 44 26 3 = true := vizMemCalc_run_97_44_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_7 : PLift (cut 97 44 29 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_44_7 : cut 97 44 29 4 = true := vizMemCalc_run_97_44_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_44_8 : PLift (rest 97 44 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_44_8 : rest 97 44 33 = true := vizMemCalc_run_97_44_8.down
theorem row_97_44 : Rows 97 44 45 := single (bind run_97_44_0 (bind run_97_44_1 (bind run_97_44_2 (bind run_97_44_3 (bind run_97_44_4 (bind run_97_44_5 (bind run_97_44_6 (bind run_97_44_7 run_97_44_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_17_0 : PLift (cut 98 17 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_17_0 : cut 98 17 0 18 = true := vizMemCalc_run_98_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_17_1 : PLift (rest 98 17 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_17_1 : rest 98 17 18 = true := vizMemCalc_run_98_17_1.down
theorem row_98_17 : Rows 98 17 18 := single (bind run_98_17_0 run_98_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_62_0 : PLift (cut 98 62 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_62_0 : cut 98 62 0 14 = true := vizMemCalc_run_98_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_62_1 : PLift (cut 98 62 14 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_62_1 : cut 98 62 14 18 = true := vizMemCalc_run_98_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_62_2 : PLift (rest 98 62 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_62_2 : rest 98 62 32 = true := vizMemCalc_run_98_62_2.down
theorem row_98_62 : Rows 98 62 63 := single (bind run_98_62_0 (bind run_98_62_1 run_98_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_31_0 : PLift (cut 101 31 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_31_0 : cut 101 31 0 22 = true := vizMemCalc_run_101_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_31_1 : PLift (rest 101 31 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_31_1 : rest 101 31 22 = true := vizMemCalc_run_101_31_1.down
theorem row_101_31 : Rows 101 31 32 := single (bind run_101_31_0 run_101_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_45_0 : PLift (cut 102 45 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_45_0 : cut 102 45 0 16 = true := vizMemCalc_run_102_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_45_1 : PLift (cut 102 45 16 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_45_1 : cut 102 45 16 13 = true := vizMemCalc_run_102_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_45_2 : PLift (rest 102 45 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_45_2 : rest 102 45 29 = true := vizMemCalc_run_102_45_2.down
theorem row_102_45 : Rows 102 45 46 := single (bind run_102_45_0 (bind run_102_45_1 run_102_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_9_0 : PLift (cut 105 9 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_9_0 : cut 105 9 0 22 = true := vizMemCalc_run_105_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_9_1 : PLift (cut 105 9 22 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_9_1 : cut 105 9 22 13 = true := vizMemCalc_run_105_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_9_2 : PLift (rest 105 9 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_9_2 : rest 105 9 35 = true := vizMemCalc_run_105_9_2.down
theorem row_105_9 : Rows 105 9 10 := single (bind run_105_9_0 (bind run_105_9_1 run_105_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_52_0 : PLift (cut 105 52 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_52_0 : cut 105 52 0 27 = true := vizMemCalc_run_105_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_52_1 : PLift (rest 105 52 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_52_1 : rest 105 52 27 = true := vizMemCalc_run_105_52_1.down
theorem row_105_52 : Rows 105 52 53 := single (bind run_105_52_0 run_105_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_99_0 : PLift (cut 105 99 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_99_0 : cut 105 99 0 7 = true := vizMemCalc_run_105_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_99_1 : PLift (rest 105 99 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_99_1 : rest 105 99 7 = true := vizMemCalc_run_105_99_1.down
theorem row_105_99 : Rows 105 99 100 := single (bind run_105_99_0 run_105_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_101_0 : PLift (cut 105 101 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_101_0 : cut 105 101 0 5 = true := vizMemCalc_run_105_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_101_1 : PLift (rest 105 101 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_101_1 : rest 105 101 5 = true := vizMemCalc_run_105_101_1.down
theorem row_105_101 : Rows 105 101 102 := single (bind run_105_101_0 run_105_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_0 : PLift (many 107 0 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_0 : many 107 0 5 = true := vizMemCalc_run_107_0.down
theorem row_107_0 : Rows 107 0 5 := block run_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_30_0 : PLift (rest 109 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_30_0 : rest 109 30 0 = true := vizMemCalc_run_109_30_0.down
theorem row_109_30 : Rows 109 30 31 := single run_109_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_69_0 : PLift (rest 109 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_69_0 : rest 109 69 0 = true := vizMemCalc_run_109_69_0.down
theorem row_109_69 : Rows 109 69 70 := single run_109_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_112_0 : PLift (many 112 0 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_112_0 : many 112 0 5 = true := vizMemCalc_run_112_0.down
theorem row_112_0 : Rows 112 0 5 := block run_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_10_0 : PLift (rest 115 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_115_10_0 : rest 115 10 0 = true := vizMemCalc_run_115_10_0.down
theorem row_115_10 : Rows 115 10 11 := single run_115_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_92_0 : PLift (cut 119 92 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_92_0 : cut 119 92 0 18 = true := vizMemCalc_run_119_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_92_1 : PLift (cut 119 92 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_92_1 : cut 119 92 18 8 = true := vizMemCalc_run_119_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_92_2 : PLift (rest 119 92 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_92_2 : rest 119 92 26 = true := vizMemCalc_run_119_92_2.down
theorem row_119_92 : Rows 119 92 93 := single (bind run_119_92_0 (bind run_119_92_1 run_119_92_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_36_0 : PLift (cut 121 36 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_36_0 : cut 121 36 0 1 = true := vizMemCalc_run_121_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_36_1 : PLift (rest 121 36 1 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_36_1 : rest 121 36 1 = true := vizMemCalc_run_121_36_1.down
theorem row_121_36 : Rows 121 36 37 := single (bind run_121_36_0 run_121_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_41 : PLift (many 123 41 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_123_41 : many 123 41 8 = true := vizMemCalc_run_123_41.down
theorem row_123_41 : Rows 123 41 49 := block run_123_41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_28_0 : PLift (cut 124 28 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_28_0 : cut 124 28 0 21 = true := vizMemCalc_run_124_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_28_1 : PLift (rest 124 28 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_28_1 : rest 124 28 21 = true := vizMemCalc_run_124_28_1.down
theorem row_124_28 : Rows 124 28 29 := single (bind run_124_28_0 run_124_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_75_0 : PLift (cut 125 75 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_75_0 : cut 125 75 0 8 = true := vizMemCalc_run_125_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_75_1 : PLift (rest 125 75 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_75_1 : rest 125 75 8 = true := vizMemCalc_run_125_75_1.down
theorem row_125_75 : Rows 125 75 76 := single (bind run_125_75_0 run_125_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_5_0 : PLift (rest 127 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_5_0 : rest 127 5 0 = true := vizMemCalc_run_127_5_0.down
theorem row_127_5 : Rows 127 5 6 := single run_127_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_4_0 : PLift (rest 128 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_4_0 : rest 128 4 0 = true := vizMemCalc_run_128_4_0.down
theorem row_128_4 : Rows 128 4 5 := single run_128_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_34_0 : PLift (cut 129 34 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_34_0 : cut 129 34 0 16 = true := vizMemCalc_run_129_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_34_1 : PLift (cut 129 34 16 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_34_1 : cut 129 34 16 17 = true := vizMemCalc_run_129_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_34_2 : PLift (rest 129 34 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_34_2 : rest 129 34 33 = true := vizMemCalc_run_129_34_2.down
theorem row_129_34 : Rows 129 34 35 := single (bind run_129_34_0 (bind run_129_34_1 run_129_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_129_0 : PLift (cut 129 129 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_129_0 : cut 129 129 0 10 = true := vizMemCalc_run_129_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_129_1 : PLift (rest 129 129 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_129_1 : rest 129 129 10 = true := vizMemCalc_run_129_129_1.down
theorem row_129_129 : Rows 129 129 130 := single (bind run_129_129_0 run_129_129_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_12_0 : PLift (rest 130 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_12_0 : rest 130 12 0 = true := vizMemCalc_run_130_12_0.down
theorem row_130_12 : Rows 130 12 13 := single run_130_12_0


end KTen.SupportBatch
