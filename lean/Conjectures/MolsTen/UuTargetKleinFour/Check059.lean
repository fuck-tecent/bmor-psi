import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_4_0 : PLift (cut 6 4 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_4_0 : cut 6 4 0 7 = true := vizMemCalc_run_6_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_4_1 : PLift (cut 6 4 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_4_1 : cut 6 4 7 3 = true := vizMemCalc_run_6_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_4_2 : PLift (rest 6 4 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_4_2 : rest 6 4 10 = true := vizMemCalc_run_6_4_2.down
theorem row_6_4 : Rows 6 4 5 := single (bind run_6_4_0 (bind run_6_4_1 run_6_4_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_23 : PLift (many 23 23 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_23 : many 23 23 2 = true := vizMemCalc_run_23_23.down
theorem row_23_23 : Rows 23 23 25 := block run_23_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_25 : PLift (many 23 25 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_25 : many 23 25 5 = true := vizMemCalc_run_23_25.down
theorem row_23_25 : Rows 23 25 30 := block run_23_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_22_0 : PLift (cut 28 22 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_22_0 : cut 28 22 0 18 = true := vizMemCalc_run_28_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_22_1 : PLift (cut 28 22 18 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_22_1 : cut 28 22 18 15 = true := vizMemCalc_run_28_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_22_2 : PLift (rest 28 22 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_22_2 : rest 28 22 33 = true := vizMemCalc_run_28_22_2.down
theorem row_28_22 : Rows 28 22 23 := single (bind run_28_22_0 (bind run_28_22_1 run_28_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_2_0 : PLift (rest 36 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_2_0 : rest 36 2 0 = true := vizMemCalc_run_36_2_0.down
theorem row_36_2 : Rows 36 2 3 := single run_36_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_34_0 : PLift (rest 46 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_34_0 : rest 46 34 0 = true := vizMemCalc_run_46_34_0.down
theorem row_46_34 : Rows 46 34 35 := single run_46_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_41_0 : PLift (cut 47 41 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_41_0 : cut 47 41 0 15 = true := vizMemCalc_run_47_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_41_1 : PLift (cut 47 41 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_41_1 : cut 47 41 15 5 = true := vizMemCalc_run_47_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_41_2 : PLift (rest 47 41 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_41_2 : rest 47 41 20 = true := vizMemCalc_run_47_41_2.down
theorem row_47_41 : Rows 47 41 42 := single (bind run_47_41_0 (bind run_47_41_1 run_47_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_27_0 : PLift (cut 50 27 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_27_0 : cut 50 27 0 26 = true := vizMemCalc_run_50_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_27_1 : PLift (rest 50 27 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_27_1 : rest 50 27 26 = true := vizMemCalc_run_50_27_1.down
theorem row_50_27 : Rows 50 27 28 := single (bind run_50_27_0 run_50_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_82_0 : PLift (rest 50 82 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_82_0 : rest 50 82 0 = true := vizMemCalc_run_50_82_0.down
theorem row_50_82 : Rows 50 82 83 := single run_50_82_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_121_0 : PLift (cut 50 121 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_121_0 : cut 50 121 0 8 = true := vizMemCalc_run_50_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_121_1 : PLift (rest 50 121 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_121_1 : rest 50 121 8 = true := vizMemCalc_run_50_121_1.down
theorem row_50_121 : Rows 50 121 122 := single (bind run_50_121_0 run_50_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_3_0 : PLift (rest 51 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_3_0 : rest 51 3 0 = true := vizMemCalc_run_51_3_0.down
theorem row_51_3 : Rows 51 3 4 := single run_51_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_76_0 : PLift (cut 51 76 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_76_0 : cut 51 76 0 7 = true := vizMemCalc_run_51_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_76_1 : PLift (cut 51 76 7 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_76_1 : cut 51 76 7 9 = true := vizMemCalc_run_51_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_76_2 : PLift (cut 51 76 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_76_2 : cut 51 76 16 6 = true := vizMemCalc_run_51_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_76_3 : PLift (rest 51 76 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_76_3 : rest 51 76 22 = true := vizMemCalc_run_51_76_3.down
theorem row_51_76 : Rows 51 76 77 := single (bind run_51_76_0 (bind run_51_76_1 (bind run_51_76_2 run_51_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_95 : PLift (many 51 95 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_95 : many 51 95 2 = true := vizMemCalc_run_51_95.down
theorem row_51_95 : Rows 51 95 97 := block run_51_95

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_103_0 : PLift (cut 51 103 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_103_0 : cut 51 103 0 7 = true := vizMemCalc_run_51_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_103_1 : PLift (rest 51 103 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_103_1 : rest 51 103 7 = true := vizMemCalc_run_51_103_1.down
theorem row_51_103 : Rows 51 103 104 := single (bind run_51_103_0 run_51_103_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_0_0 : PLift (cut 52 0 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_0_0 : cut 52 0 0 19 = true := vizMemCalc_run_52_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_0_1 : PLift (cut 52 0 19 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_0_1 : cut 52 0 19 16 = true := vizMemCalc_run_52_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_0_2 : PLift (rest 52 0 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_0_2 : rest 52 0 35 = true := vizMemCalc_run_52_0_2.down
theorem row_52_0 : Rows 52 0 1 := single (bind run_52_0_0 (bind run_52_0_1 run_52_0_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_49_0 : PLift (cut 52 49 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_49_0 : cut 52 49 0 6 = true := vizMemCalc_run_52_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_49_1 : PLift (cut 52 49 6 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_49_1 : cut 52 49 6 11 = true := vizMemCalc_run_52_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_49_2 : PLift (cut 52 49 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_49_2 : cut 52 49 17 10 = true := vizMemCalc_run_52_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_49_3 : PLift (cut 52 49 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_49_3 : cut 52 49 27 8 = true := vizMemCalc_run_52_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_49_4 : PLift (cut 52 49 35 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_49_4 : cut 52 49 35 4 = true := vizMemCalc_run_52_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_49_5 : PLift (cut 52 49 39 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_49_5 : cut 52 49 39 1 = true := vizMemCalc_run_52_49_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_49_6 : PLift (rest 52 49 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_49_6 : rest 52 49 40 = true := vizMemCalc_run_52_49_6.down
theorem row_52_49 : Rows 52 49 50 := single (bind run_52_49_0 (bind run_52_49_1 (bind run_52_49_2 (bind run_52_49_3 (bind run_52_49_4 (bind run_52_49_5 run_52_49_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_70_0 : PLift (rest 52 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_70_0 : rest 52 70 0 = true := vizMemCalc_run_52_70_0.down
theorem row_52_70 : Rows 52 70 71 := single run_52_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_71_0 : PLift (rest 52 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_71_0 : rest 52 71 0 = true := vizMemCalc_run_52_71_0.down
theorem row_52_71 : Rows 52 71 72 := single run_52_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_0 : PLift (cut 52 83 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_83_0 : cut 52 83 0 6 = true := vizMemCalc_run_52_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_1 : PLift (cut 52 83 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_83_1 : cut 52 83 6 3 = true := vizMemCalc_run_52_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_2 : PLift (cut 52 83 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_83_2 : cut 52 83 9 2 = true := vizMemCalc_run_52_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_3 : PLift (cut 52 83 11 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_83_3 : cut 52 83 11 2 = true := vizMemCalc_run_52_83_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_4 : PLift (cut 52 83 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_83_4 : cut 52 83 13 4 = true := vizMemCalc_run_52_83_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_5 : PLift (cut 52 83 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_83_5 : cut 52 83 17 3 = true := vizMemCalc_run_52_83_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_6 : PLift (cut 52 83 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_83_6 : cut 52 83 20 3 = true := vizMemCalc_run_52_83_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_83_7 : PLift (rest 52 83 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_83_7 : rest 52 83 23 = true := vizMemCalc_run_52_83_7.down
theorem row_52_83 : Rows 52 83 84 := single (bind run_52_83_0 (bind run_52_83_1 (bind run_52_83_2 (bind run_52_83_3 (bind run_52_83_4 (bind run_52_83_5 (bind run_52_83_6 run_52_83_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_48_0 : PLift (cut 54 48 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_48_0 : cut 54 48 0 30 = true := vizMemCalc_run_54_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_48_1 : PLift (rest 54 48 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_48_1 : rest 54 48 30 = true := vizMemCalc_run_54_48_1.down
theorem row_54_48 : Rows 54 48 49 := single (bind run_54_48_0 run_54_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_92 : PLift (many 54 92 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_92 : many 54 92 2 = true := vizMemCalc_run_54_92.down
theorem row_54_92 : Rows 54 92 94 := block run_54_92

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_65_0 : PLift (rest 55 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_65_0 : rest 55 65 0 = true := vizMemCalc_run_55_65_0.down
theorem row_55_65 : Rows 55 65 66 := single run_55_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_25_0 : PLift (cut 58 25 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_25_0 : cut 58 25 0 9 = true := vizMemCalc_run_58_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_25_1 : PLift (cut 58 25 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_25_1 : cut 58 25 9 10 = true := vizMemCalc_run_58_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_25_2 : PLift (cut 58 25 19 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_25_2 : cut 58 25 19 15 = true := vizMemCalc_run_58_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_25_3 : PLift (rest 58 25 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_25_3 : rest 58 25 34 = true := vizMemCalc_run_58_25_3.down
theorem row_58_25 : Rows 58 25 26 := single (bind run_58_25_0 (bind run_58_25_1 (bind run_58_25_2 run_58_25_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_26_0 : PLift (cut 59 26 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_26_0 : cut 59 26 0 24 = true := vizMemCalc_run_59_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_26_1 : PLift (cut 59 26 24 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_26_1 : cut 59 26 24 13 = true := vizMemCalc_run_59_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_26_2 : PLift (cut 59 26 37 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_26_2 : cut 59 26 37 4 = true := vizMemCalc_run_59_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_26_3 : PLift (rest 59 26 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_26_3 : rest 59 26 41 = true := vizMemCalc_run_59_26_3.down
theorem row_59_26 : Rows 59 26 27 := single (bind run_59_26_0 (bind run_59_26_1 (bind run_59_26_2 run_59_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_39_0 : PLift (cut 59 39 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_39_0 : cut 59 39 0 14 = true := vizMemCalc_run_59_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_39_1 : PLift (cut 59 39 14 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_39_1 : cut 59 39 14 15 = true := vizMemCalc_run_59_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_39_2 : PLift (cut 59 39 29 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_39_2 : cut 59 39 29 2 = true := vizMemCalc_run_59_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_39_3 : PLift (cut 59 39 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_39_3 : cut 59 39 31 4 = true := vizMemCalc_run_59_39_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_39_4 : PLift (rest 59 39 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_39_4 : rest 59 39 35 = true := vizMemCalc_run_59_39_4.down
theorem row_59_39 : Rows 59 39 40 := single (bind run_59_39_0 (bind run_59_39_1 (bind run_59_39_2 (bind run_59_39_3 run_59_39_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_65_0 : PLift (rest 59 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_65_0 : rest 59 65 0 = true := vizMemCalc_run_59_65_0.down
theorem row_59_65 : Rows 59 65 66 := single run_59_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_22_0 : PLift (rest 62 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_22_0 : rest 62 22 0 = true := vizMemCalc_run_62_22_0.down
theorem row_62_22 : Rows 62 22 23 := single run_62_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_0_0 : PLift (rest 68 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_0_0 : rest 68 0 0 = true := vizMemCalc_run_68_0_0.down
theorem row_68_0 : Rows 68 0 1 := single run_68_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_25 : PLift (many 68 25 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_25 : many 68 25 2 = true := vizMemCalc_run_68_25.down
theorem row_68_25 : Rows 68 25 27 := block run_68_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_56 : PLift (many 68 56 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_56 : many 68 56 9 = true := vizMemCalc_run_68_56.down
theorem row_68_56 : Rows 68 56 65 := block run_68_56

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_49_0 : PLift (cut 70 49 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_49_0 : cut 70 49 0 19 = true := vizMemCalc_run_70_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_49_1 : PLift (rest 70 49 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_49_1 : rest 70 49 19 = true := vizMemCalc_run_70_49_1.down
theorem row_70_49 : Rows 70 49 50 := single (bind run_70_49_0 run_70_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_58_0 : PLift (cut 70 58 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_58_0 : cut 70 58 0 9 = true := vizMemCalc_run_70_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_58_1 : PLift (cut 70 58 9 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_58_1 : cut 70 58 9 16 = true := vizMemCalc_run_70_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_58_2 : PLift (rest 70 58 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_58_2 : rest 70 58 25 = true := vizMemCalc_run_70_58_2.down
theorem row_70_58 : Rows 70 58 59 := single (bind run_70_58_0 (bind run_70_58_1 run_70_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_29_0 : PLift (cut 71 29 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_29_0 : cut 71 29 0 11 = true := vizMemCalc_run_71_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_29_1 : PLift (cut 71 29 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_29_1 : cut 71 29 11 3 = true := vizMemCalc_run_71_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_29_2 : PLift (cut 71 29 14 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_29_2 : cut 71 29 14 9 = true := vizMemCalc_run_71_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_29_3 : PLift (cut 71 29 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_29_3 : cut 71 29 23 5 = true := vizMemCalc_run_71_29_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_29_4 : PLift (rest 71 29 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_29_4 : rest 71 29 28 = true := vizMemCalc_run_71_29_4.down
theorem row_71_29 : Rows 71 29 30 := single (bind run_71_29_0 (bind run_71_29_1 (bind run_71_29_2 (bind run_71_29_3 run_71_29_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_49_0 : PLift (cut 71 49 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_49_0 : cut 71 49 0 12 = true := vizMemCalc_run_71_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_49_1 : PLift (cut 71 49 12 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_49_1 : cut 71 49 12 1 = true := vizMemCalc_run_71_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_49_2 : PLift (cut 71 49 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_49_2 : cut 71 49 13 7 = true := vizMemCalc_run_71_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_49_3 : PLift (cut 71 49 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_49_3 : cut 71 49 20 1 = true := vizMemCalc_run_71_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_49_4 : PLift (cut 71 49 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_49_4 : cut 71 49 21 1 = true := vizMemCalc_run_71_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_49_5 : PLift (rest 71 49 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_49_5 : rest 71 49 22 = true := vizMemCalc_run_71_49_5.down
theorem row_71_49 : Rows 71 49 50 := single (bind run_71_49_0 (bind run_71_49_1 (bind run_71_49_2 (bind run_71_49_3 (bind run_71_49_4 run_71_49_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_69 : PLift (many 71 69 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_69 : many 71 69 2 = true := vizMemCalc_run_71_69.down
theorem row_71_69 : Rows 71 69 71 := block run_71_69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_45_0 : PLift (cut 73 45 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_45_0 : cut 73 45 0 38 = true := vizMemCalc_run_73_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_45_1 : PLift (rest 73 45 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_45_1 : rest 73 45 38 = true := vizMemCalc_run_73_45_1.down
theorem row_73_45 : Rows 73 45 46 := single (bind run_73_45_0 run_73_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_92_0 : PLift (cut 73 92 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_92_0 : cut 73 92 0 5 = true := vizMemCalc_run_73_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_92_1 : PLift (rest 73 92 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_92_1 : rest 73 92 5 = true := vizMemCalc_run_73_92_1.down
theorem row_73_92 : Rows 73 92 93 := single (bind run_73_92_0 run_73_92_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_43_0 : PLift (cut 74 43 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_43_0 : cut 74 43 0 14 = true := vizMemCalc_run_74_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_43_1 : PLift (cut 74 43 14 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_43_1 : cut 74 43 14 15 = true := vizMemCalc_run_74_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_43_2 : PLift (cut 74 43 29 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_43_2 : cut 74 43 29 19 = true := vizMemCalc_run_74_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_43_3 : PLift (rest 74 43 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_43_3 : rest 74 43 48 = true := vizMemCalc_run_74_43_3.down
theorem row_74_43 : Rows 74 43 44 := single (bind run_74_43_0 (bind run_74_43_1 (bind run_74_43_2 run_74_43_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_86_0 : PLift (cut 74 86 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_86_0 : cut 74 86 0 17 = true := vizMemCalc_run_74_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_86_1 : PLift (cut 74 86 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_86_1 : cut 74 86 17 5 = true := vizMemCalc_run_74_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_86_2 : PLift (rest 74 86 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_86_2 : rest 74 86 22 = true := vizMemCalc_run_74_86_2.down
theorem row_74_86 : Rows 74 86 87 := single (bind run_74_86_0 (bind run_74_86_1 run_74_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_129_0 : PLift (cut 74 129 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_129_0 : cut 74 129 0 5 = true := vizMemCalc_run_74_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_129_1 : PLift (cut 74 129 5 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_129_1 : cut 74 129 5 7 = true := vizMemCalc_run_74_129_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_129_2 : PLift (rest 74 129 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_129_2 : rest 74 129 12 = true := vizMemCalc_run_74_129_2.down
theorem row_74_129 : Rows 74 129 130 := single (bind run_74_129_0 (bind run_74_129_1 run_74_129_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_44_0 : PLift (cut 76 44 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_44_0 : cut 76 44 0 5 = true := vizMemCalc_run_76_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_44_1 : PLift (cut 76 44 5 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_44_1 : cut 76 44 5 16 = true := vizMemCalc_run_76_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_44_2 : PLift (cut 76 44 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_44_2 : cut 76 44 21 9 = true := vizMemCalc_run_76_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_44_3 : PLift (cut 76 44 30 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_44_3 : cut 76 44 30 12 = true := vizMemCalc_run_76_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_44_4 : PLift (rest 76 44 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_44_4 : rest 76 44 42 = true := vizMemCalc_run_76_44_4.down
theorem row_76_44 : Rows 76 44 45 := single (bind run_76_44_0 (bind run_76_44_1 (bind run_76_44_2 (bind run_76_44_3 run_76_44_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_108_0 : PLift (rest 80 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_108_0 : rest 80 108 0 = true := vizMemCalc_run_80_108_0.down
theorem row_80_108 : Rows 80 108 109 := single run_80_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_22_0 : PLift (cut 81 22 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_22_0 : cut 81 22 0 14 = true := vizMemCalc_run_81_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_22_1 : PLift (rest 81 22 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_22_1 : rest 81 22 14 = true := vizMemCalc_run_81_22_1.down
theorem row_81_22 : Rows 81 22 23 := single (bind run_81_22_0 run_81_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_10_0 : PLift (rest 82 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_10_0 : rest 82 10 0 = true := vizMemCalc_run_82_10_0.down
theorem row_82_10 : Rows 82 10 11 := single run_82_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_31_0 : PLift (cut 82 31 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_31_0 : cut 82 31 0 35 = true := vizMemCalc_run_82_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_31_1 : PLift (rest 82 31 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_31_1 : rest 82 31 35 = true := vizMemCalc_run_82_31_1.down
theorem row_82_31 : Rows 82 31 32 := single (bind run_82_31_0 run_82_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_82_0 : PLift (rest 84 82 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_82_0 : rest 84 82 0 = true := vizMemCalc_run_84_82_0.down
theorem row_84_82 : Rows 84 82 83 := single run_84_82_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_102_0 : PLift (rest 84 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_102_0 : rest 84 102 0 = true := vizMemCalc_run_84_102_0.down
theorem row_84_102 : Rows 84 102 103 := single run_84_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_70_0 : PLift (rest 86 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_70_0 : rest 86 70 0 = true := vizMemCalc_run_86_70_0.down
theorem row_86_70 : Rows 86 70 71 := single run_86_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_27_0 : PLift (rest 87 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_27_0 : rest 87 27 0 = true := vizMemCalc_run_87_27_0.down
theorem row_87_27 : Rows 87 27 28 := single run_87_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_3_0 : PLift (cut 88 3 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_3_0 : cut 88 3 0 28 = true := vizMemCalc_run_88_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_3_1 : PLift (rest 88 3 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_3_1 : rest 88 3 28 = true := vizMemCalc_run_88_3_1.down
theorem row_88_3 : Rows 88 3 4 := single (bind run_88_3_0 run_88_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_27_0 : PLift (cut 88 27 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_27_0 : cut 88 27 0 34 = true := vizMemCalc_run_88_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_27_1 : PLift (rest 88 27 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_27_1 : rest 88 27 34 = true := vizMemCalc_run_88_27_1.down
theorem row_88_27 : Rows 88 27 28 := single (bind run_88_27_0 run_88_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_124 : PLift (many 88 124 35 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_88_124 : many 88 124 35 = true := vizMemCalc_run_88_124.down
theorem row_88_124 : Rows 88 124 159 := block run_88_124

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_57_0 : PLift (cut 89 57 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_57_0 : cut 89 57 0 19 = true := vizMemCalc_run_89_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_57_1 : PLift (cut 89 57 19 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_57_1 : cut 89 57 19 13 = true := vizMemCalc_run_89_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_57_2 : PLift (cut 89 57 32 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_57_2 : cut 89 57 32 5 = true := vizMemCalc_run_89_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_57_3 : PLift (rest 89 57 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_57_3 : rest 89 57 37 = true := vizMemCalc_run_89_57_3.down
theorem row_89_57 : Rows 89 57 58 := single (bind run_89_57_0 (bind run_89_57_1 (bind run_89_57_2 run_89_57_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_74_0 : PLift (cut 89 74 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_74_0 : cut 89 74 0 8 = true := vizMemCalc_run_89_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_74_1 : PLift (cut 89 74 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_74_1 : cut 89 74 8 2 = true := vizMemCalc_run_89_74_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_74_2 : PLift (rest 89 74 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_74_2 : rest 89 74 10 = true := vizMemCalc_run_89_74_2.down
theorem row_89_74 : Rows 89 74 75 := single (bind run_89_74_0 (bind run_89_74_1 run_89_74_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_93_0 : PLift (cut 89 93 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_93_0 : cut 89 93 0 2 = true := vizMemCalc_run_89_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_93_1 : PLift (cut 89 93 2 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_93_1 : cut 89 93 2 2 = true := vizMemCalc_run_89_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_93_2 : PLift (rest 89 93 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_93_2 : rest 89 93 4 = true := vizMemCalc_run_89_93_2.down
theorem row_89_93 : Rows 89 93 94 := single (bind run_89_93_0 (bind run_89_93_1 run_89_93_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_47_0 : PLift (cut 90 47 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_47_0 : cut 90 47 0 13 = true := vizMemCalc_run_90_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_47_1 : PLift (cut 90 47 13 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_47_1 : cut 90 47 13 19 = true := vizMemCalc_run_90_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_47_2 : PLift (rest 90 47 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_47_2 : rest 90 47 32 = true := vizMemCalc_run_90_47_2.down
theorem row_90_47 : Rows 90 47 48 := single (bind run_90_47_0 (bind run_90_47_1 run_90_47_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_113_0 : PLift (rest 90 113 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_113_0 : rest 90 113 0 = true := vizMemCalc_run_90_113_0.down
theorem row_90_113 : Rows 90 113 114 := single run_90_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_108_0 : PLift (rest 98 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_108_0 : rest 98 108 0 = true := vizMemCalc_run_98_108_0.down
theorem row_98_108 : Rows 98 108 109 := single run_98_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_38_0 : PLift (cut 100 38 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_38_0 : cut 100 38 0 13 = true := vizMemCalc_run_100_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_38_1 : PLift (rest 100 38 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_38_1 : rest 100 38 13 = true := vizMemCalc_run_100_38_1.down
theorem row_100_38 : Rows 100 38 39 := single (bind run_100_38_0 run_100_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_34_0 : PLift (cut 101 34 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_34_0 : cut 101 34 0 11 = true := vizMemCalc_run_101_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_34_1 : PLift (cut 101 34 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_34_1 : cut 101 34 11 6 = true := vizMemCalc_run_101_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_34_2 : PLift (rest 101 34 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_34_2 : rest 101 34 17 = true := vizMemCalc_run_101_34_2.down
theorem row_101_34 : Rows 101 34 35 := single (bind run_101_34_0 (bind run_101_34_1 run_101_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_71_0 : PLift (cut 101 71 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_71_0 : cut 101 71 0 4 = true := vizMemCalc_run_101_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_71_1 : PLift (rest 101 71 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_71_1 : rest 101 71 4 = true := vizMemCalc_run_101_71_1.down
theorem row_101_71 : Rows 101 71 72 := single (bind run_101_71_0 run_101_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_104_0 : PLift (cut 101 104 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_104_0 : cut 101 104 0 3 = true := vizMemCalc_run_101_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_104_1 : PLift (rest 101 104 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_104_1 : rest 101 104 3 = true := vizMemCalc_run_101_104_1.down
theorem row_101_104 : Rows 101 104 105 := single (bind run_101_104_0 run_101_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_29_0 : PLift (cut 102 29 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_29_0 : cut 102 29 0 20 = true := vizMemCalc_run_102_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_29_1 : PLift (rest 102 29 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_29_1 : rest 102 29 20 = true := vizMemCalc_run_102_29_1.down
theorem row_102_29 : Rows 102 29 30 := single (bind run_102_29_0 run_102_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_63_0 : PLift (cut 102 63 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_63_0 : cut 102 63 0 3 = true := vizMemCalc_run_102_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_63_1 : PLift (cut 102 63 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_63_1 : cut 102 63 3 3 = true := vizMemCalc_run_102_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_63_2 : PLift (rest 102 63 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_63_2 : rest 102 63 6 = true := vizMemCalc_run_102_63_2.down
theorem row_102_63 : Rows 102 63 64 := single (bind run_102_63_0 (bind run_102_63_1 run_102_63_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_43_0 : PLift (rest 103 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_43_0 : rest 103 43 0 = true := vizMemCalc_run_103_43_0.down
theorem row_103_43 : Rows 103 43 44 := single run_103_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_54_0 : PLift (cut 103 54 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_54_0 : cut 103 54 0 35 = true := vizMemCalc_run_103_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_54_1 : PLift (rest 103 54 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_54_1 : rest 103 54 35 = true := vizMemCalc_run_103_54_1.down
theorem row_103_54 : Rows 103 54 55 := single (bind run_103_54_0 run_103_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_39_0 : PLift (cut 105 39 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_39_0 : cut 105 39 0 26 = true := vizMemCalc_run_105_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_39_1 : PLift (rest 105 39 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_39_1 : rest 105 39 26 = true := vizMemCalc_run_105_39_1.down
theorem row_105_39 : Rows 105 39 40 := single (bind run_105_39_0 run_105_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_60_0 : PLift (cut 118 60 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_60_0 : cut 118 60 0 11 = true := vizMemCalc_run_118_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_60_1 : PLift (rest 118 60 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_60_1 : rest 118 60 11 = true := vizMemCalc_run_118_60_1.down
theorem row_118_60 : Rows 118 60 61 := single (bind run_118_60_0 run_118_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_63_0 : PLift (rest 118 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_63_0 : rest 118 63 0 = true := vizMemCalc_run_118_63_0.down
theorem row_118_63 : Rows 118 63 64 := single run_118_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_98_0 : PLift (cut 118 98 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_98_0 : cut 118 98 0 7 = true := vizMemCalc_run_118_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_98_1 : PLift (rest 118 98 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_98_1 : rest 118 98 7 = true := vizMemCalc_run_118_98_1.down
theorem row_118_98 : Rows 118 98 99 := single (bind run_118_98_0 run_118_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_104_0 : PLift (rest 118 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_104_0 : rest 118 104 0 = true := vizMemCalc_run_118_104_0.down
theorem row_118_104 : Rows 118 104 105 := single run_118_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_29_0 : PLift (cut 119 29 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_29_0 : cut 119 29 0 24 = true := vizMemCalc_run_119_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_29_1 : PLift (cut 119 29 24 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_29_1 : cut 119 29 24 7 = true := vizMemCalc_run_119_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_29_2 : PLift (rest 119 29 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_29_2 : rest 119 29 31 = true := vizMemCalc_run_119_29_2.down
theorem row_119_29 : Rows 119 29 30 := single (bind run_119_29_0 (bind run_119_29_1 run_119_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_7_0 : PLift (rest 120 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_120_7_0 : rest 120 7 0 = true := vizMemCalc_run_120_7_0.down
theorem row_120_7 : Rows 120 7 8 := single run_120_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_61_0 : PLift (rest 124 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_61_0 : rest 124 61 0 = true := vizMemCalc_run_124_61_0.down
theorem row_124_61 : Rows 124 61 62 := single run_124_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_63_0 : PLift (cut 124 63 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_63_0 : cut 124 63 0 6 = true := vizMemCalc_run_124_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_63_1 : PLift (rest 124 63 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_63_1 : rest 124 63 6 = true := vizMemCalc_run_124_63_1.down
theorem row_124_63 : Rows 124 63 64 := single (bind run_124_63_0 run_124_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_26_0 : PLift (cut 127 26 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_26_0 : cut 127 26 0 17 = true := vizMemCalc_run_127_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_26_1 : PLift (rest 127 26 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_26_1 : rest 127 26 17 = true := vizMemCalc_run_127_26_1.down
theorem row_127_26 : Rows 127 26 27 := single (bind run_127_26_0 run_127_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_67_0 : PLift (rest 129 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_67_0 : rest 129 67 0 = true := vizMemCalc_run_129_67_0.down
theorem row_129_67 : Rows 129 67 68 := single run_129_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_4_0 : PLift (cut 130 4 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_4_0 : cut 130 4 0 5 = true := vizMemCalc_run_130_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_4_1 : PLift (rest 130 4 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_4_1 : rest 130 4 5 = true := vizMemCalc_run_130_4_1.down
theorem row_130_4 : Rows 130 4 5 := single (bind run_130_4_0 run_130_4_1)


end KTen.SupportBatch
