import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_5_0 : PLift (rest 17 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_17_5_0 : rest 17 5 0 = true := vizMemCalc_run_17_5_0.down
theorem row_17_5 : Rows 17 5 6 := single run_17_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_9_0 : PLift (rest 20 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_9_0 : rest 20 9 0 = true := vizMemCalc_run_20_9_0.down
theorem row_20_9 : Rows 20 9 10 := single run_20_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_45 : PLift (many 21 45 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_21_45 : many 21 45 8 = true := vizMemCalc_run_21_45.down
theorem row_21_45 : Rows 21 45 53 := block run_21_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_1_0 : PLift (rest 25 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_1_0 : rest 25 1 0 = true := vizMemCalc_run_25_1_0.down
theorem row_25_1 : Rows 25 1 2 := single run_25_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_45 : PLift (many 26 45 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_45 : many 26 45 6 = true := vizMemCalc_run_26_45.down
theorem row_26_45 : Rows 26 45 51 := block run_26_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_27_0 : PLift (rest 28 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_27_0 : rest 28 27 0 = true := vizMemCalc_run_28_27_0.down
theorem row_28_27 : Rows 28 27 28 := single run_28_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_23 : PLift (many 36 23 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_23 : many 36 23 2 = true := vizMemCalc_run_36_23.down
theorem row_36_23 : Rows 36 23 25 := block run_36_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_43_8 : PLift (many 43 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_43_8 : many 43 8 2 = true := vizMemCalc_run_43_8.down
theorem row_43_8 : Rows 43 8 10 := block run_43_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_3_0 : PLift (cut 47 3 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_3_0 : cut 47 3 0 9 = true := vizMemCalc_run_47_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_3_1 : PLift (rest 47 3 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_3_1 : rest 47 3 9 = true := vizMemCalc_run_47_3_1.down
theorem row_47_3 : Rows 47 3 4 := single (bind run_47_3_0 run_47_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_43_0 : PLift (cut 47 43 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_43_0 : cut 47 43 0 8 = true := vizMemCalc_run_47_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_43_1 : PLift (cut 47 43 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_43_1 : cut 47 43 8 6 = true := vizMemCalc_run_47_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_43_2 : PLift (cut 47 43 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_43_2 : cut 47 43 14 6 = true := vizMemCalc_run_47_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_43_3 : PLift (cut 47 43 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_43_3 : cut 47 43 20 9 = true := vizMemCalc_run_47_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_43_4 : PLift (rest 47 43 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_43_4 : rest 47 43 29 = true := vizMemCalc_run_47_43_4.down
theorem row_47_43 : Rows 47 43 44 := single (bind run_47_43_0 (bind run_47_43_1 (bind run_47_43_2 (bind run_47_43_3 run_47_43_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_67_0 : PLift (rest 47 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_67_0 : rest 47 67 0 = true := vizMemCalc_run_47_67_0.down
theorem row_47_67 : Rows 47 67 68 := single run_47_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_42_0 : PLift (cut 48 42 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_42_0 : cut 48 42 0 23 = true := vizMemCalc_run_48_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_42_1 : PLift (cut 48 42 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_42_1 : cut 48 42 23 11 = true := vizMemCalc_run_48_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_42_2 : PLift (rest 48 42 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_42_2 : rest 48 42 34 = true := vizMemCalc_run_48_42_2.down
theorem row_48_42 : Rows 48 42 43 := single (bind run_48_42_0 (bind run_48_42_1 run_48_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_23_0 : PLift (cut 49 23 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_23_0 : cut 49 23 0 33 = true := vizMemCalc_run_49_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_23_1 : PLift (rest 49 23 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_23_1 : rest 49 23 33 = true := vizMemCalc_run_49_23_1.down
theorem row_49_23 : Rows 49 23 24 := single (bind run_49_23_0 run_49_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_77_0 : PLift (cut 49 77 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_77_0 : cut 49 77 0 10 = true := vizMemCalc_run_49_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_77_1 : PLift (cut 49 77 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_77_1 : cut 49 77 10 4 = true := vizMemCalc_run_49_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_77_2 : PLift (cut 49 77 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_77_2 : cut 49 77 14 11 = true := vizMemCalc_run_49_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_77_3 : PLift (rest 49 77 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_77_3 : rest 49 77 25 = true := vizMemCalc_run_49_77_3.down
theorem row_49_77 : Rows 49 77 78 := single (bind run_49_77_0 (bind run_49_77_1 (bind run_49_77_2 run_49_77_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_90_0 : PLift (cut 50 90 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_90_0 : cut 50 90 0 7 = true := vizMemCalc_run_50_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_90_1 : PLift (cut 50 90 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_90_1 : cut 50 90 7 3 = true := vizMemCalc_run_50_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_90_2 : PLift (cut 50 90 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_90_2 : cut 50 90 10 4 = true := vizMemCalc_run_50_90_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_90_3 : PLift (cut 50 90 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_90_3 : cut 50 90 14 8 = true := vizMemCalc_run_50_90_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_90_4 : PLift (cut 50 90 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_90_4 : cut 50 90 22 6 = true := vizMemCalc_run_50_90_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_90_5 : PLift (rest 50 90 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_90_5 : rest 50 90 28 = true := vizMemCalc_run_50_90_5.down
theorem row_50_90 : Rows 50 90 91 := single (bind run_50_90_0 (bind run_50_90_1 (bind run_50_90_2 (bind run_50_90_3 (bind run_50_90_4 run_50_90_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_2_0 : PLift (cut 51 2 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_2_0 : cut 51 2 0 17 = true := vizMemCalc_run_51_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_2_1 : PLift (rest 51 2 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_2_1 : rest 51 2 17 = true := vizMemCalc_run_51_2_1.down
theorem row_51_2 : Rows 51 2 3 := single (bind run_51_2_0 run_51_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_67_0 : PLift (rest 51 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_67_0 : rest 51 67 0 = true := vizMemCalc_run_51_67_0.down
theorem row_51_67 : Rows 51 67 68 := single run_51_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_104_0 : PLift (cut 52 104 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_104_0 : cut 52 104 0 5 = true := vizMemCalc_run_52_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_104_1 : PLift (rest 52 104 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_104_1 : rest 52 104 5 = true := vizMemCalc_run_52_104_1.down
theorem row_52_104 : Rows 52 104 105 := single (bind run_52_104_0 run_52_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_96 : PLift (many 54 96 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_96 : many 54 96 2 = true := vizMemCalc_run_54_96.down
theorem row_54_96 : Rows 54 96 98 := block run_54_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_1_0 : PLift (cut 59 1 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_1_0 : cut 59 1 0 30 = true := vizMemCalc_run_59_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_1_1 : PLift (rest 59 1 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_1_1 : rest 59 1 30 = true := vizMemCalc_run_59_1_1.down
theorem row_59_1 : Rows 59 1 2 := single (bind run_59_1_0 run_59_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_36_0 : PLift (cut 59 36 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_36_0 : cut 59 36 0 26 = true := vizMemCalc_run_59_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_36_1 : PLift (cut 59 36 26 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_36_1 : cut 59 36 26 7 = true := vizMemCalc_run_59_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_36_2 : PLift (cut 59 36 33 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_36_2 : cut 59 36 33 2 = true := vizMemCalc_run_59_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_36_3 : PLift (rest 59 36 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_36_3 : rest 59 36 35 = true := vizMemCalc_run_59_36_3.down
theorem row_59_36 : Rows 59 36 37 := single (bind run_59_36_0 (bind run_59_36_1 (bind run_59_36_2 run_59_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_102_0 : PLift (cut 59 102 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_102_0 : cut 59 102 0 9 = true := vizMemCalc_run_59_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_102_1 : PLift (rest 59 102 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_102_1 : rest 59 102 9 = true := vizMemCalc_run_59_102_1.down
theorem row_59_102 : Rows 59 102 103 := single (bind run_59_102_0 run_59_102_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_0_0 : PLift (rest 66 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_0_0 : rest 66 0 0 = true := vizMemCalc_run_66_0_0.down
theorem row_66_0 : Rows 66 0 1 := single run_66_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_37_0 : PLift (rest 69 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_37_0 : rest 69 37 0 = true := vizMemCalc_run_69_37_0.down
theorem row_69_37 : Rows 69 37 38 := single run_69_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_39_0 : PLift (cut 69 39 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_39_0 : cut 69 39 0 22 = true := vizMemCalc_run_69_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_39_1 : PLift (rest 69 39 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_39_1 : rest 69 39 22 = true := vizMemCalc_run_69_39_1.down
theorem row_69_39 : Rows 69 39 40 := single (bind run_69_39_0 run_69_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_64_0 : PLift (rest 69 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_64_0 : rest 69 64 0 = true := vizMemCalc_run_69_64_0.down
theorem row_69_64 : Rows 69 64 65 := single run_69_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_61_0 : PLift (cut 70 61 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_61_0 : cut 70 61 0 27 = true := vizMemCalc_run_70_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_61_1 : PLift (rest 70 61 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_61_1 : rest 70 61 27 = true := vizMemCalc_run_70_61_1.down
theorem row_70_61 : Rows 70 61 62 := single (bind run_70_61_0 run_70_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_81_0 : PLift (cut 70 81 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_81_0 : cut 70 81 0 11 = true := vizMemCalc_run_70_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_81_1 : PLift (rest 70 81 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_81_1 : rest 70 81 11 = true := vizMemCalc_run_70_81_1.down
theorem row_70_81 : Rows 70 81 82 := single (bind run_70_81_0 run_70_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_101_0 : PLift (cut 70 101 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_101_0 : cut 70 101 0 9 = true := vizMemCalc_run_70_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_101_1 : PLift (rest 70 101 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_101_1 : rest 70 101 9 = true := vizMemCalc_run_70_101_1.down
theorem row_70_101 : Rows 70 101 102 := single (bind run_70_101_0 run_70_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_111_0 : PLift (cut 70 111 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_111_0 : cut 70 111 0 4 = true := vizMemCalc_run_70_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_111_1 : PLift (rest 70 111 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_111_1 : rest 70 111 4 = true := vizMemCalc_run_70_111_1.down
theorem row_70_111 : Rows 70 111 112 := single (bind run_70_111_0 run_70_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_35_0 : PLift (rest 71 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_35_0 : rest 71 35 0 = true := vizMemCalc_run_71_35_0.down
theorem row_71_35 : Rows 71 35 36 := single run_71_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_55_0 : PLift (cut 71 55 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_55_0 : cut 71 55 0 16 = true := vizMemCalc_run_71_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_55_1 : PLift (cut 71 55 16 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_55_1 : cut 71 55 16 10 = true := vizMemCalc_run_71_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_55_2 : PLift (rest 71 55 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_55_2 : rest 71 55 26 = true := vizMemCalc_run_71_55_2.down
theorem row_71_55 : Rows 71 55 56 := single (bind run_71_55_0 (bind run_71_55_1 run_71_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_25_0 : PLift (cut 75 25 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_25_0 : cut 75 25 0 28 = true := vizMemCalc_run_75_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_25_1 : PLift (rest 75 25 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_25_1 : rest 75 25 28 = true := vizMemCalc_run_75_25_1.down
theorem row_75_25 : Rows 75 25 26 := single (bind run_75_25_0 run_75_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_54_0 : PLift (cut 75 54 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_54_0 : cut 75 54 0 25 = true := vizMemCalc_run_75_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_54_1 : PLift (rest 75 54 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_54_1 : rest 75 54 25 = true := vizMemCalc_run_75_54_1.down
theorem row_75_54 : Rows 75 54 55 := single (bind run_75_54_0 run_75_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_66_0 : PLift (cut 75 66 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_66_0 : cut 75 66 0 3 = true := vizMemCalc_run_75_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_66_1 : PLift (rest 75 66 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_66_1 : rest 75 66 3 = true := vizMemCalc_run_75_66_1.down
theorem row_75_66 : Rows 75 66 67 := single (bind run_75_66_0 run_75_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_13_0 : PLift (cut 76 13 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_13_0 : cut 76 13 0 18 = true := vizMemCalc_run_76_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_13_1 : PLift (rest 76 13 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_13_1 : rest 76 13 18 = true := vizMemCalc_run_76_13_1.down
theorem row_76_13 : Rows 76 13 14 := single (bind run_76_13_0 run_76_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_116_0 : PLift (rest 76 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_116_0 : rest 76 116 0 = true := vizMemCalc_run_76_116_0.down
theorem row_76_116 : Rows 76 116 117 := single run_76_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_124_0 : PLift (cut 76 124 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_124_0 : cut 76 124 0 10 = true := vizMemCalc_run_76_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_124_1 : PLift (rest 76 124 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_124_1 : rest 76 124 10 = true := vizMemCalc_run_76_124_1.down
theorem row_76_124 : Rows 76 124 125 := single (bind run_76_124_0 run_76_124_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_4_0 : PLift (cut 82 4 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_4_0 : cut 82 4 0 21 = true := vizMemCalc_run_82_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_4_1 : PLift (rest 82 4 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_4_1 : rest 82 4 21 = true := vizMemCalc_run_82_4_1.down
theorem row_82_4 : Rows 82 4 5 := single (bind run_82_4_0 run_82_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_69_0 : PLift (cut 82 69 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_69_0 : cut 82 69 0 11 = true := vizMemCalc_run_82_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_69_1 : PLift (rest 82 69 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_69_1 : rest 82 69 11 = true := vizMemCalc_run_82_69_1.down
theorem row_82_69 : Rows 82 69 70 := single (bind run_82_69_0 run_82_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_14_0 : PLift (cut 84 14 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_14_0 : cut 84 14 0 5 = true := vizMemCalc_run_84_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_14_1 : PLift (cut 84 14 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_14_1 : cut 84 14 5 1 = true := vizMemCalc_run_84_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_14_2 : PLift (cut 84 14 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_14_2 : cut 84 14 6 7 = true := vizMemCalc_run_84_14_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_14_3 : PLift (rest 84 14 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_14_3 : rest 84 14 13 = true := vizMemCalc_run_84_14_3.down
theorem row_84_14 : Rows 84 14 15 := single (bind run_84_14_0 (bind run_84_14_1 (bind run_84_14_2 run_84_14_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_4_0 : PLift (cut 85 4 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_4_0 : cut 85 4 0 5 = true := vizMemCalc_run_85_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_4_1 : PLift (cut 85 4 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_4_1 : cut 85 4 5 1 = true := vizMemCalc_run_85_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_4_2 : PLift (rest 85 4 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_4_2 : rest 85 4 6 = true := vizMemCalc_run_85_4_2.down
theorem row_85_4 : Rows 85 4 5 := single (bind run_85_4_0 (bind run_85_4_1 run_85_4_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_19_0 : PLift (cut 85 19 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_19_0 : cut 85 19 0 4 = true := vizMemCalc_run_85_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_19_1 : PLift (cut 85 19 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_19_1 : cut 85 19 4 3 = true := vizMemCalc_run_85_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_19_2 : PLift (rest 85 19 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_19_2 : rest 85 19 7 = true := vizMemCalc_run_85_19_2.down
theorem row_85_19 : Rows 85 19 20 := single (bind run_85_19_0 (bind run_85_19_1 run_85_19_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_11_0 : PLift (rest 87 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_11_0 : rest 87 11 0 = true := vizMemCalc_run_87_11_0.down
theorem row_87_11 : Rows 87 11 12 := single run_87_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_87_0 : PLift (rest 87 87 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_87_0 : rest 87 87 0 = true := vizMemCalc_run_87_87_0.down
theorem row_87_87 : Rows 87 87 88 := single run_87_87_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_111_0 : PLift (cut 88 111 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_111_0 : cut 88 111 0 7 = true := vizMemCalc_run_88_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_111_1 : PLift (cut 88 111 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_111_1 : cut 88 111 7 7 = true := vizMemCalc_run_88_111_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_111_2 : PLift (rest 88 111 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_111_2 : rest 88 111 14 = true := vizMemCalc_run_88_111_2.down
theorem row_88_111 : Rows 88 111 112 := single (bind run_88_111_0 (bind run_88_111_1 run_88_111_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_0 : PLift (cut 89 80 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_0 : cut 89 80 0 6 = true := vizMemCalc_run_89_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_1 : PLift (cut 89 80 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_1 : cut 89 80 6 2 = true := vizMemCalc_run_89_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_2 : PLift (cut 89 80 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_2 : cut 89 80 8 3 = true := vizMemCalc_run_89_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_3 : PLift (cut 89 80 11 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_3 : cut 89 80 11 2 = true := vizMemCalc_run_89_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_4 : PLift (cut 89 80 13 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_4 : cut 89 80 13 1 = true := vizMemCalc_run_89_80_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_5 : PLift (cut 89 80 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_5 : cut 89 80 14 1 = true := vizMemCalc_run_89_80_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_6 : PLift (cut 89 80 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_6 : cut 89 80 15 6 = true := vizMemCalc_run_89_80_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_7 : PLift (cut 89 80 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_7 : cut 89 80 21 1 = true := vizMemCalc_run_89_80_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_8 : PLift (cut 89 80 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_8 : cut 89 80 22 3 = true := vizMemCalc_run_89_80_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_9 : PLift (cut 89 80 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_80_9 : cut 89 80 25 4 = true := vizMemCalc_run_89_80_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_80_10 : PLift (rest 89 80 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_80_10 : rest 89 80 29 = true := vizMemCalc_run_89_80_10.down
theorem row_89_80 : Rows 89 80 81 := single (bind run_89_80_0 (bind run_89_80_1 (bind run_89_80_2 (bind run_89_80_3 (bind run_89_80_4 (bind run_89_80_5 (bind run_89_80_6 (bind run_89_80_7 (bind run_89_80_8 (bind run_89_80_9 run_89_80_10))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_37_0 : PLift (rest 97 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_37_0 : rest 97 37 0 = true := vizMemCalc_run_97_37_0.down
theorem row_97_37 : Rows 97 37 38 := single run_97_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_39_0 : PLift (cut 97 39 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_39_0 : cut 97 39 0 8 = true := vizMemCalc_run_97_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_39_1 : PLift (cut 97 39 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_39_1 : cut 97 39 8 5 = true := vizMemCalc_run_97_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_39_2 : PLift (cut 97 39 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_39_2 : cut 97 39 13 5 = true := vizMemCalc_run_97_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_39_3 : PLift (cut 97 39 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_39_3 : cut 97 39 18 4 = true := vizMemCalc_run_97_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_39_4 : PLift (cut 97 39 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_39_4 : cut 97 39 22 6 = true := vizMemCalc_run_97_39_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_39_5 : PLift (cut 97 39 28 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_39_5 : cut 97 39 28 2 = true := vizMemCalc_run_97_39_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_39_6 : PLift (rest 97 39 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_39_6 : rest 97 39 30 = true := vizMemCalc_run_97_39_6.down
theorem row_97_39 : Rows 97 39 40 := single (bind run_97_39_0 (bind run_97_39_1 (bind run_97_39_2 (bind run_97_39_3 (bind run_97_39_4 (bind run_97_39_5 run_97_39_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_55_0 : PLift (cut 97 55 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_55_0 : cut 97 55 0 12 = true := vizMemCalc_run_97_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_55_1 : PLift (cut 97 55 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_55_1 : cut 97 55 12 11 = true := vizMemCalc_run_97_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_55_2 : PLift (cut 97 55 23 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_55_2 : cut 97 55 23 16 = true := vizMemCalc_run_97_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_55_3 : PLift (rest 97 55 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_55_3 : rest 97 55 39 = true := vizMemCalc_run_97_55_3.down
theorem row_97_55 : Rows 97 55 56 := single (bind run_97_55_0 (bind run_97_55_1 (bind run_97_55_2 run_97_55_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_119_0 : PLift (cut 98 119 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_119_0 : cut 98 119 0 9 = true := vizMemCalc_run_98_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_119_1 : PLift (rest 98 119 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_119_1 : rest 98 119 9 = true := vizMemCalc_run_98_119_1.down
theorem row_98_119 : Rows 98 119 120 := single (bind run_98_119_0 run_98_119_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_6_0 : PLift (cut 100 6 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_6_0 : cut 100 6 0 5 = true := vizMemCalc_run_100_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_6_1 : PLift (cut 100 6 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_6_1 : cut 100 6 5 2 = true := vizMemCalc_run_100_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_6_2 : PLift (rest 100 6 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_6_2 : rest 100 6 7 = true := vizMemCalc_run_100_6_2.down
theorem row_100_6 : Rows 100 6 7 := single (bind run_100_6_0 (bind run_100_6_1 run_100_6_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_25_0 : PLift (cut 100 25 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_25_0 : cut 100 25 0 4 = true := vizMemCalc_run_100_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_25_1 : PLift (cut 100 25 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_25_1 : cut 100 25 4 2 = true := vizMemCalc_run_100_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_25_2 : PLift (cut 100 25 6 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_25_2 : cut 100 25 6 9 = true := vizMemCalc_run_100_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_25_3 : PLift (rest 100 25 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_25_3 : rest 100 25 15 = true := vizMemCalc_run_100_25_3.down
theorem row_100_25 : Rows 100 25 26 := single (bind run_100_25_0 (bind run_100_25_1 (bind run_100_25_2 run_100_25_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_17_0 : PLift (rest 101 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_17_0 : rest 101 17 0 = true := vizMemCalc_run_101_17_0.down
theorem row_101_17 : Rows 101 17 18 := single run_101_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_56_0 : PLift (cut 101 56 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_56_0 : cut 101 56 0 7 = true := vizMemCalc_run_101_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_56_1 : PLift (cut 101 56 7 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_56_1 : cut 101 56 7 14 = true := vizMemCalc_run_101_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_56_2 : PLift (cut 101 56 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_56_2 : cut 101 56 21 9 = true := vizMemCalc_run_101_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_56_3 : PLift (rest 101 56 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_56_3 : rest 101 56 30 = true := vizMemCalc_run_101_56_3.down
theorem row_101_56 : Rows 101 56 57 := single (bind run_101_56_0 (bind run_101_56_1 (bind run_101_56_2 run_101_56_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_15_0 : PLift (cut 102 15 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_15_0 : cut 102 15 0 17 = true := vizMemCalc_run_102_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_15_1 : PLift (cut 102 15 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_15_1 : cut 102 15 17 5 = true := vizMemCalc_run_102_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_15_2 : PLift (rest 102 15 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_15_2 : rest 102 15 22 = true := vizMemCalc_run_102_15_2.down
theorem row_102_15 : Rows 102 15 16 := single (bind run_102_15_0 (bind run_102_15_1 run_102_15_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_85_0 : PLift (cut 102 85 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_85_0 : cut 102 85 0 18 = true := vizMemCalc_run_102_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_85_1 : PLift (rest 102 85 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_85_1 : rest 102 85 18 = true := vizMemCalc_run_102_85_1.down
theorem row_102_85 : Rows 102 85 86 := single (bind run_102_85_0 run_102_85_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_112_0 : PLift (rest 102 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_112_0 : rest 102 112 0 = true := vizMemCalc_run_102_112_0.down
theorem row_102_112 : Rows 102 112 113 := single run_102_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_116_0 : PLift (rest 102 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_116_0 : rest 102 116 0 = true := vizMemCalc_run_102_116_0.down
theorem row_102_116 : Rows 102 116 117 := single run_102_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_60 : PLift (many 103 60 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_60 : many 103 60 2 = true := vizMemCalc_run_103_60.down
theorem row_103_60 : Rows 103 60 62 := block run_103_60

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_6_0 : PLift (cut 105 6 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_6_0 : cut 105 6 0 16 = true := vizMemCalc_run_105_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_6_1 : PLift (cut 105 6 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_6_1 : cut 105 6 16 7 = true := vizMemCalc_run_105_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_6_2 : PLift (cut 105 6 23 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_6_2 : cut 105 6 23 1 = true := vizMemCalc_run_105_6_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_6_3 : PLift (rest 105 6 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_6_3 : rest 105 6 24 = true := vizMemCalc_run_105_6_3.down
theorem row_105_6 : Rows 105 6 7 := single (bind run_105_6_0 (bind run_105_6_1 (bind run_105_6_2 run_105_6_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_72_0 : PLift (cut 105 72 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_72_0 : cut 105 72 0 9 = true := vizMemCalc_run_105_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_72_1 : PLift (cut 105 72 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_72_1 : cut 105 72 9 5 = true := vizMemCalc_run_105_72_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_72_2 : PLift (rest 105 72 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_72_2 : rest 105 72 14 = true := vizMemCalc_run_105_72_2.down
theorem row_105_72 : Rows 105 72 73 := single (bind run_105_72_0 (bind run_105_72_1 run_105_72_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_19_0 : PLift (rest 109 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_19_0 : rest 109 19 0 = true := vizMemCalc_run_109_19_0.down
theorem row_109_19 : Rows 109 19 20 := single run_109_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_49_0 : PLift (rest 109 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_49_0 : rest 109 49 0 = true := vizMemCalc_run_109_49_0.down
theorem row_109_49 : Rows 109 49 50 := single run_109_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_3_0 : PLift (rest 110 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_110_3_0 : rest 110 3 0 = true := vizMemCalc_run_110_3_0.down
theorem row_110_3 : Rows 110 3 4 := single run_110_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_111_14 : PLift (many 111 14 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_111_14 : many 111 14 6 = true := vizMemCalc_run_111_14.down
theorem row_111_14 : Rows 111 14 20 := block run_111_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_0 : PLift (many 113 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_0 : many 113 0 4 = true := vizMemCalc_run_113_0.down
theorem row_113_0 : Rows 113 0 4 := block run_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_0 : PLift (many 115 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_0 : many 115 0 2 = true := vizMemCalc_run_115_0.down
theorem row_115_0 : Rows 115 0 2 := block run_115_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_47_0 : PLift (cut 118 47 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_47_0 : cut 118 47 0 10 = true := vizMemCalc_run_118_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_47_1 : PLift (cut 118 47 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_47_1 : cut 118 47 10 9 = true := vizMemCalc_run_118_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_47_2 : PLift (cut 118 47 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_47_2 : cut 118 47 19 7 = true := vizMemCalc_run_118_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_47_3 : PLift (cut 118 47 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_47_3 : cut 118 47 26 4 = true := vizMemCalc_run_118_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_47_4 : PLift (rest 118 47 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_47_4 : rest 118 47 30 = true := vizMemCalc_run_118_47_4.down
theorem row_118_47 : Rows 118 47 48 := single (bind run_118_47_0 (bind run_118_47_1 (bind run_118_47_2 (bind run_118_47_3 run_118_47_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_113_0 : PLift (cut 118 113 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_113_0 : cut 118 113 0 6 = true := vizMemCalc_run_118_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_113_1 : PLift (cut 118 113 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_113_1 : cut 118 113 6 6 = true := vizMemCalc_run_118_113_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_113_2 : PLift (rest 118 113 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_113_2 : rest 118 113 12 = true := vizMemCalc_run_118_113_2.down
theorem row_118_113 : Rows 118 113 114 := single (bind run_118_113_0 (bind run_118_113_1 run_118_113_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_85_0 : PLift (cut 119 85 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_85_0 : cut 119 85 0 8 = true := vizMemCalc_run_119_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_85_1 : PLift (cut 119 85 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_85_1 : cut 119 85 8 4 = true := vizMemCalc_run_119_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_85_2 : PLift (cut 119 85 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_85_2 : cut 119 85 12 4 = true := vizMemCalc_run_119_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_85_3 : PLift (cut 119 85 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_85_3 : cut 119 85 16 5 = true := vizMemCalc_run_119_85_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_85_4 : PLift (rest 119 85 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_85_4 : rest 119 85 21 = true := vizMemCalc_run_119_85_4.down
theorem row_119_85 : Rows 119 85 86 := single (bind run_119_85_0 (bind run_119_85_1 (bind run_119_85_2 (bind run_119_85_3 run_119_85_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_6_0 : PLift (rest 122 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_6_0 : rest 122 6 0 = true := vizMemCalc_run_122_6_0.down
theorem row_122_6 : Rows 122 6 7 := single run_122_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_16 : PLift (many 123 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_123_16 : many 123 16 2 = true := vizMemCalc_run_123_16.down
theorem row_123_16 : Rows 123 16 18 := block run_123_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_28_0 : PLift (cut 123 28 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_28_0 : cut 123 28 0 3 = true := vizMemCalc_run_123_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_28_1 : PLift (rest 123 28 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_28_1 : rest 123 28 3 = true := vizMemCalc_run_123_28_1.down
theorem row_123_28 : Rows 123 28 29 := single (bind run_123_28_0 run_123_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_80_0 : PLift (rest 124 80 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_80_0 : rest 124 80 0 = true := vizMemCalc_run_124_80_0.down
theorem row_124_80 : Rows 124 80 81 := single run_124_80_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_51_0 : PLift (cut 125 51 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_51_0 : cut 125 51 0 13 = true := vizMemCalc_run_125_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_51_1 : PLift (cut 125 51 13 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_51_1 : cut 125 51 13 19 = true := vizMemCalc_run_125_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_51_2 : PLift (rest 125 51 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_51_2 : rest 125 51 32 = true := vizMemCalc_run_125_51_2.down
theorem row_125_51 : Rows 125 51 52 := single (bind run_125_51_0 (bind run_125_51_1 run_125_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_80_0 : PLift (cut 127 80 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_80_0 : cut 127 80 0 8 = true := vizMemCalc_run_127_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_80_1 : PLift (cut 127 80 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_80_1 : cut 127 80 8 6 = true := vizMemCalc_run_127_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_80_2 : PLift (rest 127 80 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_80_2 : rest 127 80 14 = true := vizMemCalc_run_127_80_2.down
theorem row_127_80 : Rows 127 80 81 := single (bind run_127_80_0 (bind run_127_80_1 run_127_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_121_0 : PLift (cut 129 121 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_121_0 : cut 129 121 0 14 = true := vizMemCalc_run_129_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_121_1 : PLift (rest 129 121 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_121_1 : rest 129 121 14 = true := vizMemCalc_run_129_121_1.down
theorem row_129_121 : Rows 129 121 122 := single (bind run_129_121_0 run_129_121_1)


end KTen.SupportBatch
