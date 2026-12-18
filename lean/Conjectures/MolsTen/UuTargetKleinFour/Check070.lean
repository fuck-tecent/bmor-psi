import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_1_0 : PLift (cut 6 1 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_1_0 : cut 6 1 0 6 = true := vizMemCalc_run_6_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_1_1 : PLift (rest 6 1 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_1_1 : rest 6 1 6 = true := vizMemCalc_run_6_1_1.down
theorem row_6_1 : Rows 6 1 2 := single (bind run_6_1_0 run_6_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_7_0 : PLift (many 7 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_7_0 : many 7 0 2 = true := vizMemCalc_run_7_0.down
theorem row_7_0 : Rows 7 0 2 := block run_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_43 : PLift (many 20 43 21 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_43 : many 20 43 21 = true := vizMemCalc_run_20_43.down
theorem row_20_43 : Rows 20 43 64 := block run_20_43

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_11 : PLift (many 26 11 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_11 : many 26 11 3 = true := vizMemCalc_run_26_11.down
theorem row_26_11 : Rows 26 11 14 := block run_26_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_32 : PLift (many 28 32 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_32 : many 28 32 2 = true := vizMemCalc_run_28_32.down
theorem row_28_32 : Rows 28 32 34 := block run_28_32

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_60 : PLift (many 28 60 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_60 : many 28 60 2 = true := vizMemCalc_run_28_60.down
theorem row_28_60 : Rows 28 60 62 := block run_28_60

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_27 : PLift (many 36 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_27 : many 36 27 2 = true := vizMemCalc_run_36_27.down
theorem row_36_27 : Rows 36 27 29 := block run_36_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_35 : PLift (many 36 35 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_35 : many 36 35 3 = true := vizMemCalc_run_36_35.down
theorem row_36_35 : Rows 36 35 38 := block run_36_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_20_0 : PLift (rest 37 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_20_0 : rest 37 20 0 = true := vizMemCalc_run_37_20_0.down
theorem row_37_20 : Rows 37 20 21 := single run_37_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_42_0 : PLift (rest 45 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_42_0 : rest 45 42 0 = true := vizMemCalc_run_45_42_0.down
theorem row_45_42 : Rows 45 42 43 := single run_45_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_67_0 : PLift (rest 46 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_67_0 : rest 46 67 0 = true := vizMemCalc_run_46_67_0.down
theorem row_46_67 : Rows 46 67 68 := single run_46_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_81_0 : PLift (cut 46 81 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_81_0 : cut 46 81 0 9 = true := vizMemCalc_run_46_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_81_1 : PLift (cut 46 81 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_81_1 : cut 46 81 9 7 = true := vizMemCalc_run_46_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_81_2 : PLift (cut 46 81 16 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_81_2 : cut 46 81 16 8 = true := vizMemCalc_run_46_81_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_81_3 : PLift (rest 46 81 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_81_3 : rest 46 81 24 = true := vizMemCalc_run_46_81_3.down
theorem row_46_81 : Rows 46 81 82 := single (bind run_46_81_0 (bind run_46_81_1 (bind run_46_81_2 run_46_81_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_35_0 : PLift (cut 47 35 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_35_0 : cut 47 35 0 25 = true := vizMemCalc_run_47_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_35_1 : PLift (rest 47 35 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_35_1 : rest 47 35 25 = true := vizMemCalc_run_47_35_1.down
theorem row_47_35 : Rows 47 35 36 := single (bind run_47_35_0 run_47_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_66 : PLift (many 48 66 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_66 : many 48 66 2 = true := vizMemCalc_run_48_66.down
theorem row_48_66 : Rows 48 66 68 := block run_48_66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_52_0 : PLift (cut 49 52 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_52_0 : cut 49 52 0 34 = true := vizMemCalc_run_49_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_52_1 : PLift (rest 49 52 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_52_1 : rest 49 52 34 = true := vizMemCalc_run_49_52_1.down
theorem row_49_52 : Rows 49 52 53 := single (bind run_49_52_0 run_49_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_45_0 : PLift (cut 50 45 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_45_0 : cut 50 45 0 24 = true := vizMemCalc_run_50_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_45_1 : PLift (cut 50 45 24 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_45_1 : cut 50 45 24 3 = true := vizMemCalc_run_50_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_45_2 : PLift (cut 50 45 27 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_45_2 : cut 50 45 27 12 = true := vizMemCalc_run_50_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_45_3 : PLift (rest 50 45 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_45_3 : rest 50 45 39 = true := vizMemCalc_run_50_45_3.down
theorem row_50_45 : Rows 50 45 46 := single (bind run_50_45_0 (bind run_50_45_1 (bind run_50_45_2 run_50_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_95_0 : PLift (rest 50 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_95_0 : rest 50 95 0 = true := vizMemCalc_run_50_95_0.down
theorem row_50_95 : Rows 50 95 96 := single run_50_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_130_0 : PLift (cut 50 130 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_130_0 : cut 50 130 0 12 = true := vizMemCalc_run_50_130_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_130_1 : PLift (rest 50 130 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_130_1 : rest 50 130 12 = true := vizMemCalc_run_50_130_1.down
theorem row_50_130 : Rows 50 130 131 := single (bind run_50_130_0 run_50_130_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_33_0 : PLift (cut 51 33 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_33_0 : cut 51 33 0 27 = true := vizMemCalc_run_51_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_33_1 : PLift (rest 51 33 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_33_1 : rest 51 33 27 = true := vizMemCalc_run_51_33_1.down
theorem row_51_33 : Rows 51 33 34 := single (bind run_51_33_0 run_51_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_51_0 : PLift (cut 51 51 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_51_0 : cut 51 51 0 1 = true := vizMemCalc_run_51_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_51_1 : PLift (cut 51 51 1 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_51_1 : cut 51 51 1 8 = true := vizMemCalc_run_51_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_51_2 : PLift (cut 51 51 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_51_2 : cut 51 51 9 6 = true := vizMemCalc_run_51_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_51_3 : PLift (cut 51 51 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_51_3 : cut 51 51 15 10 = true := vizMemCalc_run_51_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_51_4 : PLift (cut 51 51 25 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_51_4 : cut 51 51 25 2 = true := vizMemCalc_run_51_51_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_51_5 : PLift (cut 51 51 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_51_5 : cut 51 51 27 8 = true := vizMemCalc_run_51_51_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_51_6 : PLift (rest 51 51 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_51_6 : rest 51 51 35 = true := vizMemCalc_run_51_51_6.down
theorem row_51_51 : Rows 51 51 52 := single (bind run_51_51_0 (bind run_51_51_1 (bind run_51_51_2 (bind run_51_51_3 (bind run_51_51_4 (bind run_51_51_5 run_51_51_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_97_0 : PLift (cut 51 97 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_97_0 : cut 51 97 0 9 = true := vizMemCalc_run_51_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_97_1 : PLift (rest 51 97 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_97_1 : rest 51 97 9 = true := vizMemCalc_run_51_97_1.down
theorem row_51_97 : Rows 51 97 98 := single (bind run_51_97_0 run_51_97_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_117_0 : PLift (cut 52 117 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_117_0 : cut 52 117 0 6 = true := vizMemCalc_run_52_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_117_1 : PLift (rest 52 117 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_117_1 : rest 52 117 6 = true := vizMemCalc_run_52_117_1.down
theorem row_52_117 : Rows 52 117 118 := single (bind run_52_117_0 run_52_117_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_27_0 : PLift (cut 55 27 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_27_0 : cut 55 27 0 17 = true := vizMemCalc_run_55_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_27_1 : PLift (cut 55 27 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_27_1 : cut 55 27 17 10 = true := vizMemCalc_run_55_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_27_2 : PLift (rest 55 27 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_27_2 : rest 55 27 27 = true := vizMemCalc_run_55_27_2.down
theorem row_55_27 : Rows 55 27 28 := single (bind run_55_27_0 (bind run_55_27_1 run_55_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_48_0 : PLift (cut 55 48 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_48_0 : cut 55 48 0 9 = true := vizMemCalc_run_55_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_48_1 : PLift (rest 55 48 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_48_1 : rest 55 48 9 = true := vizMemCalc_run_55_48_1.down
theorem row_55_48 : Rows 55 48 49 := single (bind run_55_48_0 run_55_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_76_0 : PLift (cut 55 76 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_76_0 : cut 55 76 0 3 = true := vizMemCalc_run_55_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_76_1 : PLift (cut 55 76 3 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_76_1 : cut 55 76 3 5 = true := vizMemCalc_run_55_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_76_2 : PLift (cut 55 76 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_76_2 : cut 55 76 8 3 = true := vizMemCalc_run_55_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_76_3 : PLift (rest 55 76 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_76_3 : rest 55 76 11 = true := vizMemCalc_run_55_76_3.down
theorem row_55_76 : Rows 55 76 77 := single (bind run_55_76_0 (bind run_55_76_1 (bind run_55_76_2 run_55_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_105_0 : PLift (rest 55 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_105_0 : rest 55 105 0 = true := vizMemCalc_run_55_105_0.down
theorem row_55_105 : Rows 55 105 106 := single run_55_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_98_0 : PLift (cut 58 98 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_98_0 : cut 58 98 0 5 = true := vizMemCalc_run_58_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_98_1 : PLift (rest 58 98 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_98_1 : rest 58 98 5 = true := vizMemCalc_run_58_98_1.down
theorem row_58_98 : Rows 58 98 99 := single (bind run_58_98_0 run_58_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_74_0 : PLift (cut 59 74 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_74_0 : cut 59 74 0 16 = true := vizMemCalc_run_59_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_74_1 : PLift (rest 59 74 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_74_1 : rest 59 74 16 = true := vizMemCalc_run_59_74_1.down
theorem row_59_74 : Rows 59 74 75 := single (bind run_59_74_0 run_59_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_82_0 : PLift (cut 59 82 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_82_0 : cut 59 82 0 6 = true := vizMemCalc_run_59_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_82_1 : PLift (cut 59 82 6 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_82_1 : cut 59 82 6 9 = true := vizMemCalc_run_59_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_82_2 : PLift (cut 59 82 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_82_2 : cut 59 82 15 9 = true := vizMemCalc_run_59_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_82_3 : PLift (rest 59 82 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_82_3 : rest 59 82 24 = true := vizMemCalc_run_59_82_3.down
theorem row_59_82 : Rows 59 82 83 := single (bind run_59_82_0 (bind run_59_82_1 (bind run_59_82_2 run_59_82_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_9_0 : PLift (rest 62 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_9_0 : rest 62 9 0 = true := vizMemCalc_run_62_9_0.down
theorem row_62_9 : Rows 62 9 10 := single run_62_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_9_0 : PLift (rest 63 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_9_0 : rest 63 9 0 = true := vizMemCalc_run_63_9_0.down
theorem row_63_9 : Rows 63 9 10 := single run_63_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_37_0 : PLift (cut 63 37 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_37_0 : cut 63 37 0 8 = true := vizMemCalc_run_63_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_37_1 : PLift (rest 63 37 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_37_1 : rest 63 37 8 = true := vizMemCalc_run_63_37_1.down
theorem row_63_37 : Rows 63 37 38 := single (bind run_63_37_0 run_63_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_0 : PLift (many 65 0 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_0 : many 65 0 5 = true := vizMemCalc_run_65_0.down
theorem row_65_0 : Rows 65 0 5 := block run_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_27 : PLift (many 68 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_27 : many 68 27 2 = true := vizMemCalc_run_68_27.down
theorem row_68_27 : Rows 68 27 29 := block run_68_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_33_0 : PLift (cut 69 33 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_33_0 : cut 69 33 0 22 = true := vizMemCalc_run_69_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_33_1 : PLift (rest 69 33 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_33_1 : rest 69 33 22 = true := vizMemCalc_run_69_33_1.down
theorem row_69_33 : Rows 69 33 34 := single (bind run_69_33_0 run_69_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_40_0 : PLift (cut 69 40 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_40_0 : cut 69 40 0 30 = true := vizMemCalc_run_69_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_40_1 : PLift (rest 69 40 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_40_1 : rest 69 40 30 = true := vizMemCalc_run_69_40_1.down
theorem row_69_40 : Rows 69 40 41 := single (bind run_69_40_0 run_69_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_28_0 : PLift (cut 70 28 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_28_0 : cut 70 28 0 16 = true := vizMemCalc_run_70_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_28_1 : PLift (cut 70 28 16 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_28_1 : cut 70 28 16 15 = true := vizMemCalc_run_70_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_28_2 : PLift (rest 70 28 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_28_2 : rest 70 28 31 = true := vizMemCalc_run_70_28_2.down
theorem row_70_28 : Rows 70 28 29 := single (bind run_70_28_0 (bind run_70_28_1 run_70_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_16_0 : PLift (rest 72 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_16_0 : rest 72 16 0 = true := vizMemCalc_run_72_16_0.down
theorem row_72_16 : Rows 72 16 17 := single run_72_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_34_0 : PLift (cut 72 34 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_34_0 : cut 72 34 0 35 = true := vizMemCalc_run_72_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_34_1 : PLift (rest 72 34 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_34_1 : rest 72 34 35 = true := vizMemCalc_run_72_34_1.down
theorem row_72_34 : Rows 72 34 35 := single (bind run_72_34_0 run_72_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_48_0 : PLift (cut 72 48 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_48_0 : cut 72 48 0 13 = true := vizMemCalc_run_72_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_48_1 : PLift (cut 72 48 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_48_1 : cut 72 48 13 4 = true := vizMemCalc_run_72_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_48_2 : PLift (cut 72 48 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_48_2 : cut 72 48 17 6 = true := vizMemCalc_run_72_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_48_3 : PLift (cut 72 48 23 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_48_3 : cut 72 48 23 1 = true := vizMemCalc_run_72_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_48_4 : PLift (cut 72 48 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_48_4 : cut 72 48 24 6 = true := vizMemCalc_run_72_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_48_5 : PLift (rest 72 48 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_48_5 : rest 72 48 30 = true := vizMemCalc_run_72_48_5.down
theorem row_72_48 : Rows 72 48 49 := single (bind run_72_48_0 (bind run_72_48_1 (bind run_72_48_2 (bind run_72_48_3 (bind run_72_48_4 run_72_48_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_53_0 : PLift (cut 72 53 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_53_0 : cut 72 53 0 30 = true := vizMemCalc_run_72_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_53_1 : PLift (rest 72 53 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_53_1 : rest 72 53 30 = true := vizMemCalc_run_72_53_1.down
theorem row_72_53 : Rows 72 53 54 := single (bind run_72_53_0 run_72_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_59_0 : PLift (cut 72 59 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_59_0 : cut 72 59 0 13 = true := vizMemCalc_run_72_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_59_1 : PLift (cut 72 59 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_59_1 : cut 72 59 13 6 = true := vizMemCalc_run_72_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_59_2 : PLift (cut 72 59 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_59_2 : cut 72 59 19 9 = true := vizMemCalc_run_72_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_59_3 : PLift (cut 72 59 28 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_59_3 : cut 72 59 28 7 = true := vizMemCalc_run_72_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_59_4 : PLift (rest 72 59 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_59_4 : rest 72 59 35 = true := vizMemCalc_run_72_59_4.down
theorem row_72_59 : Rows 72 59 60 := single (bind run_72_59_0 (bind run_72_59_1 (bind run_72_59_2 (bind run_72_59_3 run_72_59_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_77_0 : PLift (cut 72 77 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_77_0 : cut 72 77 0 10 = true := vizMemCalc_run_72_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_77_1 : PLift (cut 72 77 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_77_1 : cut 72 77 10 4 = true := vizMemCalc_run_72_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_77_2 : PLift (cut 72 77 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_77_2 : cut 72 77 14 11 = true := vizMemCalc_run_72_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_77_3 : PLift (rest 72 77 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_77_3 : rest 72 77 25 = true := vizMemCalc_run_72_77_3.down
theorem row_72_77 : Rows 72 77 78 := single (bind run_72_77_0 (bind run_72_77_1 (bind run_72_77_2 run_72_77_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_117_0 : PLift (rest 72 117 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_117_0 : rest 72 117 0 = true := vizMemCalc_run_72_117_0.down
theorem row_72_117 : Rows 72 117 118 := single run_72_117_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_16_0 : PLift (rest 73 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_16_0 : rest 73 16 0 = true := vizMemCalc_run_73_16_0.down
theorem row_73_16 : Rows 73 16 17 := single run_73_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_49_0 : PLift (cut 74 49 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_49_0 : cut 74 49 0 8 = true := vizMemCalc_run_74_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_49_1 : PLift (cut 74 49 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_49_1 : cut 74 49 8 5 = true := vizMemCalc_run_74_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_49_2 : PLift (cut 74 49 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_49_2 : cut 74 49 13 14 = true := vizMemCalc_run_74_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_49_3 : PLift (cut 74 49 27 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_49_3 : cut 74 49 27 10 = true := vizMemCalc_run_74_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_49_4 : PLift (cut 74 49 37 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_49_4 : cut 74 49 37 6 = true := vizMemCalc_run_74_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_49_5 : PLift (cut 74 49 43 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_49_5 : cut 74 49 43 3 = true := vizMemCalc_run_74_49_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_49_6 : PLift (rest 74 49 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_49_6 : rest 74 49 46 = true := vizMemCalc_run_74_49_6.down
theorem row_74_49 : Rows 74 49 50 := single (bind run_74_49_0 (bind run_74_49_1 (bind run_74_49_2 (bind run_74_49_3 (bind run_74_49_4 (bind run_74_49_5 run_74_49_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_12_0 : PLift (cut 75 12 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_12_0 : cut 75 12 0 2 = true := vizMemCalc_run_75_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_12_1 : PLift (rest 75 12 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_12_1 : rest 75 12 2 = true := vizMemCalc_run_75_12_1.down
theorem row_75_12 : Rows 75 12 13 := single (bind run_75_12_0 run_75_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_41_0 : PLift (cut 76 41 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_41_0 : cut 76 41 0 28 = true := vizMemCalc_run_76_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_41_1 : PLift (cut 76 41 28 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_41_1 : cut 76 41 28 16 = true := vizMemCalc_run_76_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_41_2 : PLift (rest 76 41 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_41_2 : rest 76 41 44 = true := vizMemCalc_run_76_41_2.down
theorem row_76_41 : Rows 76 41 42 := single (bind run_76_41_0 (bind run_76_41_1 run_76_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_83_0 : PLift (cut 76 83 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_83_0 : cut 76 83 0 8 = true := vizMemCalc_run_76_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_83_1 : PLift (cut 76 83 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_83_1 : cut 76 83 8 7 = true := vizMemCalc_run_76_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_83_2 : PLift (cut 76 83 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_83_2 : cut 76 83 15 2 = true := vizMemCalc_run_76_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_83_3 : PLift (cut 76 83 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_83_3 : cut 76 83 17 5 = true := vizMemCalc_run_76_83_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_83_4 : PLift (rest 76 83 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_83_4 : rest 76 83 22 = true := vizMemCalc_run_76_83_4.down
theorem row_76_83 : Rows 76 83 84 := single (bind run_76_83_0 (bind run_76_83_1 (bind run_76_83_2 (bind run_76_83_3 run_76_83_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_0_0 : PLift (cut 78 0 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_0_0 : cut 78 0 0 5 = true := vizMemCalc_run_78_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_0_1 : PLift (rest 78 0 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_0_1 : rest 78 0 5 = true := vizMemCalc_run_78_0_1.down
theorem row_78_0 : Rows 78 0 1 := single (bind run_78_0_0 run_78_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_72_0 : PLift (rest 82 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_72_0 : rest 82 72 0 = true := vizMemCalc_run_82_72_0.down
theorem row_82_72 : Rows 82 72 73 := single run_82_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_38_0 : PLift (rest 84 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_38_0 : rest 84 38 0 = true := vizMemCalc_run_84_38_0.down
theorem row_84_38 : Rows 84 38 39 := single run_84_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_9_0 : PLift (cut 88 9 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_9_0 : cut 88 9 0 13 = true := vizMemCalc_run_88_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_9_1 : PLift (cut 88 9 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_9_1 : cut 88 9 13 11 = true := vizMemCalc_run_88_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_9_2 : PLift (rest 88 9 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_9_2 : rest 88 9 24 = true := vizMemCalc_run_88_9_2.down
theorem row_88_9 : Rows 88 9 10 := single (bind run_88_9_0 (bind run_88_9_1 run_88_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_50_0 : PLift (cut 89 50 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_50_0 : cut 89 50 0 17 = true := vizMemCalc_run_89_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_50_1 : PLift (cut 89 50 17 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_50_1 : cut 89 50 17 13 = true := vizMemCalc_run_89_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_50_2 : PLift (rest 89 50 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_50_2 : rest 89 50 30 = true := vizMemCalc_run_89_50_2.down
theorem row_89_50 : Rows 89 50 51 := single (bind run_89_50_0 (bind run_89_50_1 run_89_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_85 : PLift (many 89 85 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_89_85 : many 89 85 2 = true := vizMemCalc_run_89_85.down
theorem row_89_85 : Rows 89 85 87 := block run_89_85

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_11_0 : PLift (cut 90 11 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_11_0 : cut 90 11 0 22 = true := vizMemCalc_run_90_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_11_1 : PLift (cut 90 11 22 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_11_1 : cut 90 11 22 15 = true := vizMemCalc_run_90_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_11_2 : PLift (rest 90 11 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_11_2 : rest 90 11 37 = true := vizMemCalc_run_90_11_2.down
theorem row_90_11 : Rows 90 11 12 := single (bind run_90_11_0 (bind run_90_11_1 run_90_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_40_0 : PLift (cut 90 40 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_40_0 : cut 90 40 0 31 = true := vizMemCalc_run_90_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_40_1 : PLift (rest 90 40 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_40_1 : rest 90 40 31 = true := vizMemCalc_run_90_40_1.down
theorem row_90_40 : Rows 90 40 41 := single (bind run_90_40_0 run_90_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_77_0 : PLift (cut 90 77 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_77_0 : cut 90 77 0 10 = true := vizMemCalc_run_90_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_77_1 : PLift (cut 90 77 10 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_77_1 : cut 90 77 10 8 = true := vizMemCalc_run_90_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_77_2 : PLift (rest 90 77 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_77_2 : rest 90 77 18 = true := vizMemCalc_run_90_77_2.down
theorem row_90_77 : Rows 90 77 78 := single (bind run_90_77_0 (bind run_90_77_1 run_90_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_1_0 : PLift (rest 93 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_1_0 : rest 93 1 0 = true := vizMemCalc_run_93_1_0.down
theorem row_93_1 : Rows 93 1 2 := single run_93_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_30_0 : PLift (cut 97 30 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_30_0 : cut 97 30 0 13 = true := vizMemCalc_run_97_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_30_1 : PLift (cut 97 30 13 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_30_1 : cut 97 30 13 13 = true := vizMemCalc_run_97_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_30_2 : PLift (cut 97 30 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_30_2 : cut 97 30 26 5 = true := vizMemCalc_run_97_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_30_3 : PLift (cut 97 30 31 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_30_3 : cut 97 30 31 5 = true := vizMemCalc_run_97_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_30_4 : PLift (rest 97 30 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_30_4 : rest 97 30 36 = true := vizMemCalc_run_97_30_4.down
theorem row_97_30 : Rows 97 30 31 := single (bind run_97_30_0 (bind run_97_30_1 (bind run_97_30_2 (bind run_97_30_3 run_97_30_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_101_0 : PLift (rest 97 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_101_0 : rest 97 101 0 = true := vizMemCalc_run_97_101_0.down
theorem row_97_101 : Rows 97 101 102 := single run_97_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_61_0 : PLift (cut 98 61 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_61_0 : cut 98 61 0 13 = true := vizMemCalc_run_98_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_61_1 : PLift (cut 98 61 13 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_61_1 : cut 98 61 13 18 = true := vizMemCalc_run_98_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_61_2 : PLift (cut 98 61 31 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_61_2 : cut 98 61 31 9 = true := vizMemCalc_run_98_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_61_3 : PLift (rest 98 61 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_61_3 : rest 98 61 40 = true := vizMemCalc_run_98_61_3.down
theorem row_98_61 : Rows 98 61 62 := single (bind run_98_61_0 (bind run_98_61_1 (bind run_98_61_2 run_98_61_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_57_0 : PLift (cut 102 57 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_57_0 : cut 102 57 0 12 = true := vizMemCalc_run_102_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_57_1 : PLift (cut 102 57 12 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_57_1 : cut 102 57 12 15 = true := vizMemCalc_run_102_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_57_2 : PLift (cut 102 57 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_57_2 : cut 102 57 27 4 = true := vizMemCalc_run_102_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_57_3 : PLift (cut 102 57 31 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_57_3 : cut 102 57 31 11 = true := vizMemCalc_run_102_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_57_4 : PLift (rest 102 57 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_57_4 : rest 102 57 42 = true := vizMemCalc_run_102_57_4.down
theorem row_102_57 : Rows 102 57 58 := single (bind run_102_57_0 (bind run_102_57_1 (bind run_102_57_2 (bind run_102_57_3 run_102_57_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_7_0 : PLift (cut 103 7 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_7_0 : cut 103 7 0 4 = true := vizMemCalc_run_103_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_7_1 : PLift (cut 103 7 4 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_7_1 : cut 103 7 4 6 = true := vizMemCalc_run_103_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_7_2 : PLift (rest 103 7 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_7_2 : rest 103 7 10 = true := vizMemCalc_run_103_7_2.down
theorem row_103_7 : Rows 103 7 8 := single (bind run_103_7_0 (bind run_103_7_1 run_103_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_6_0 : PLift (cut 104 6 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_6_0 : cut 104 6 0 5 = true := vizMemCalc_run_104_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_6_1 : PLift (rest 104 6 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_6_1 : rest 104 6 5 = true := vizMemCalc_run_104_6_1.down
theorem row_104_6 : Rows 104 6 7 := single (bind run_104_6_0 run_104_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_28 : PLift (many 104 28 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_104_28 : many 104 28 5 = true := vizMemCalc_run_104_28.down
theorem row_104_28 : Rows 104 28 33 := block run_104_28

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_78_0 : PLift (cut 105 78 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_78_0 : cut 105 78 0 11 = true := vizMemCalc_run_105_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_78_1 : PLift (rest 105 78 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_78_1 : rest 105 78 11 = true := vizMemCalc_run_105_78_1.down
theorem row_105_78 : Rows 105 78 79 := single (bind run_105_78_0 run_105_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_105_0 : PLift (rest 105 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_105_0 : rest 105 105 0 = true := vizMemCalc_run_105_105_0.down
theorem row_105_105 : Rows 105 105 106 := single run_105_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_1 : PLift (many 109 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_1 : many 109 1 2 = true := vizMemCalc_run_109_1.down
theorem row_109_1 : Rows 109 1 3 := block run_109_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_73_0 : PLift (rest 118 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_73_0 : rest 118 73 0 = true := vizMemCalc_run_118_73_0.down
theorem row_118_73 : Rows 118 73 74 := single run_118_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_105_0 : PLift (cut 118 105 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_105_0 : cut 118 105 0 6 = true := vizMemCalc_run_118_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_105_1 : PLift (cut 118 105 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_105_1 : cut 118 105 6 2 = true := vizMemCalc_run_118_105_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_105_2 : PLift (rest 118 105 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_105_2 : rest 118 105 8 = true := vizMemCalc_run_118_105_2.down
theorem row_118_105 : Rows 118 105 106 := single (bind run_118_105_0 (bind run_118_105_1 run_118_105_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_31_0 : PLift (cut 122 31 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_31_0 : cut 122 31 0 18 = true := vizMemCalc_run_122_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_31_1 : PLift (cut 122 31 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_31_1 : cut 122 31 18 11 = true := vizMemCalc_run_122_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_31_2 : PLift (rest 122 31 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_31_2 : rest 122 31 29 = true := vizMemCalc_run_122_31_2.down
theorem row_122_31 : Rows 122 31 32 := single (bind run_122_31_0 (bind run_122_31_1 run_122_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_69 : PLift (many 124 69 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_69 : many 124 69 11 = true := vizMemCalc_run_124_69.down
theorem row_124_69 : Rows 124 69 80 := block run_124_69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_2_0 : PLift (cut 125 2 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_2_0 : cut 125 2 0 14 = true := vizMemCalc_run_125_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_2_1 : PLift (rest 125 2 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_2_1 : rest 125 2 14 = true := vizMemCalc_run_125_2_1.down
theorem row_125_2 : Rows 125 2 3 := single (bind run_125_2_0 run_125_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_83_0 : PLift (cut 125 83 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_83_0 : cut 125 83 0 19 = true := vizMemCalc_run_125_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_83_1 : PLift (rest 125 83 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_83_1 : rest 125 83 19 = true := vizMemCalc_run_125_83_1.down
theorem row_125_83 : Rows 125 83 84 := single (bind run_125_83_0 run_125_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_25_0 : PLift (cut 126 25 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_25_0 : cut 126 25 0 7 = true := vizMemCalc_run_126_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_25_1 : PLift (cut 126 25 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_25_1 : cut 126 25 7 5 = true := vizMemCalc_run_126_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_25_2 : PLift (rest 126 25 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_25_2 : rest 126 25 12 = true := vizMemCalc_run_126_25_2.down
theorem row_126_25 : Rows 126 25 26 := single (bind run_126_25_0 (bind run_126_25_1 run_126_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_122_0 : PLift (cut 129 122 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_122_0 : cut 129 122 0 4 = true := vizMemCalc_run_129_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_122_1 : PLift (cut 129 122 4 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_122_1 : cut 129 122 4 9 = true := vizMemCalc_run_129_122_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_122_2 : PLift (rest 129 122 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_122_2 : rest 129 122 13 = true := vizMemCalc_run_129_122_2.down
theorem row_129_122 : Rows 129 122 123 := single (bind run_129_122_0 (bind run_129_122_1 run_129_122_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_0_0 : PLift (rest 130 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_0_0 : rest 130 0 0 = true := vizMemCalc_run_130_0_0.down
theorem row_130_0 : Rows 130 0 1 := single run_130_0_0


end KTen.SupportBatch
