import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_17_0 : PLift (cut 17 17 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_17_17_0 : cut 17 17 0 5 = true := vizMemCalc_run_17_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_17_1 : PLift (rest 17 17 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_17_17_1 : rest 17 17 5 = true := vizMemCalc_run_17_17_1.down
theorem row_17_17 : Rows 17 17 18 := single (bind run_17_17_0 run_17_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_18_35 : PLift (many 18 35 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_18_35 : many 18 35 6 = true := vizMemCalc_run_18_35.down
theorem row_18_35 : Rows 18 35 41 := block run_18_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_1_0 : PLift (cut 20 1 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_1_0 : cut 20 1 0 5 = true := vizMemCalc_run_20_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_1_1 : PLift (rest 20 1 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_1_1 : rest 20 1 5 = true := vizMemCalc_run_20_1_1.down
theorem row_20_1 : Rows 20 1 2 := single (bind run_20_1_0 run_20_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_4 : PLift (many 20 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_4 : many 20 4 2 = true := vizMemCalc_run_20_4.down
theorem row_20_4 : Rows 20 4 6 := block run_20_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_3 : PLift (many 26 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_3 : many 26 3 2 = true := vizMemCalc_run_26_3.down
theorem row_26_3 : Rows 26 3 5 := block run_26_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_35 : PLift (many 26 35 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_35 : many 26 35 10 = true := vizMemCalc_run_26_35.down
theorem row_26_35 : Rows 26 35 45 := block run_26_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_9 : PLift (many 28 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_9 : many 28 9 2 = true := vizMemCalc_run_28_9.down
theorem row_28_9 : Rows 28 9 11 := block run_28_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_31_0 : PLift (cut 37 31 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_31_0 : cut 37 31 0 6 = true := vizMemCalc_run_37_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_31_1 : PLift (rest 37 31 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_31_1 : rest 37 31 6 = true := vizMemCalc_run_37_31_1.down
theorem row_37_31 : Rows 37 31 32 := single (bind run_37_31_0 run_37_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_28_0 : PLift (rest 47 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_28_0 : rest 47 28 0 = true := vizMemCalc_run_47_28_0.down
theorem row_47_28 : Rows 47 28 29 := single run_47_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_4 : PLift (many 48 4 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_4 : many 48 4 3 = true := vizMemCalc_run_48_4.down
theorem row_48_4 : Rows 48 4 7 := block run_48_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_74_0 : PLift (cut 49 74 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_74_0 : cut 49 74 0 5 = true := vizMemCalc_run_49_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_74_1 : PLift (cut 49 74 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_74_1 : cut 49 74 5 3 = true := vizMemCalc_run_49_74_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_74_2 : PLift (rest 49 74 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_74_2 : rest 49 74 8 = true := vizMemCalc_run_49_74_2.down
theorem row_49_74 : Rows 49 74 75 := single (bind run_49_74_0 (bind run_49_74_1 run_49_74_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_4_0 : PLift (rest 50 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_4_0 : rest 50 4 0 = true := vizMemCalc_run_50_4_0.down
theorem row_50_4 : Rows 50 4 5 := single run_50_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_12_0 : PLift (rest 50 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_12_0 : rest 50 12 0 = true := vizMemCalc_run_50_12_0.down
theorem row_50_12 : Rows 50 12 13 := single run_50_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_15_0 : PLift (cut 50 15 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_15_0 : cut 50 15 0 27 = true := vizMemCalc_run_50_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_15_1 : PLift (rest 50 15 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_15_1 : rest 50 15 27 = true := vizMemCalc_run_50_15_1.down
theorem row_50_15 : Rows 50 15 16 := single (bind run_50_15_0 run_50_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_25_0 : PLift (cut 50 25 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_25_0 : cut 50 25 0 15 = true := vizMemCalc_run_50_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_25_1 : PLift (cut 50 25 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_25_1 : cut 50 25 15 2 = true := vizMemCalc_run_50_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_25_2 : PLift (cut 50 25 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_25_2 : cut 50 25 17 10 = true := vizMemCalc_run_50_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_25_3 : PLift (cut 50 25 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_25_3 : cut 50 25 27 7 = true := vizMemCalc_run_50_25_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_25_4 : PLift (cut 50 25 34 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_25_4 : cut 50 25 34 1 = true := vizMemCalc_run_50_25_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_25_5 : PLift (rest 50 25 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_25_5 : rest 50 25 35 = true := vizMemCalc_run_50_25_5.down
theorem row_50_25 : Rows 50 25 26 := single (bind run_50_25_0 (bind run_50_25_1 (bind run_50_25_2 (bind run_50_25_3 (bind run_50_25_4 run_50_25_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_63_0 : PLift (rest 50 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_63_0 : rest 50 63 0 = true := vizMemCalc_run_50_63_0.down
theorem row_50_63 : Rows 50 63 64 := single run_50_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_117_0 : PLift (rest 50 117 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_117_0 : rest 50 117 0 = true := vizMemCalc_run_50_117_0.down
theorem row_50_117 : Rows 50 117 118 := single run_50_117_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_124_0 : PLift (cut 50 124 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_124_0 : cut 50 124 0 9 = true := vizMemCalc_run_50_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_124_1 : PLift (rest 50 124 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_124_1 : rest 50 124 9 = true := vizMemCalc_run_50_124_1.down
theorem row_50_124 : Rows 50 124 125 := single (bind run_50_124_0 run_50_124_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_65_0 : PLift (cut 52 65 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_65_0 : cut 52 65 0 21 = true := vizMemCalc_run_52_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_65_1 : PLift (rest 52 65 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_65_1 : rest 52 65 21 = true := vizMemCalc_run_52_65_1.down
theorem row_52_65 : Rows 52 65 66 := single (bind run_52_65_0 run_52_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_80_0 : PLift (cut 52 80 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_80_0 : cut 52 80 0 11 = true := vizMemCalc_run_52_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_80_1 : PLift (cut 52 80 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_80_1 : cut 52 80 11 4 = true := vizMemCalc_run_52_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_80_2 : PLift (cut 52 80 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_80_2 : cut 52 80 15 9 = true := vizMemCalc_run_52_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_80_3 : PLift (cut 52 80 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_80_3 : cut 52 80 24 4 = true := vizMemCalc_run_52_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_80_4 : PLift (rest 52 80 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_80_4 : rest 52 80 28 = true := vizMemCalc_run_52_80_4.down
theorem row_52_80 : Rows 52 80 81 := single (bind run_52_80_0 (bind run_52_80_1 (bind run_52_80_2 (bind run_52_80_3 run_52_80_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_85_0 : PLift (cut 52 85 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_85_0 : cut 52 85 0 11 = true := vizMemCalc_run_52_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_85_1 : PLift (cut 52 85 11 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_85_1 : cut 52 85 11 12 = true := vizMemCalc_run_52_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_85_2 : PLift (rest 52 85 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_85_2 : rest 52 85 23 = true := vizMemCalc_run_52_85_2.down
theorem row_52_85 : Rows 52 85 86 := single (bind run_52_85_0 (bind run_52_85_1 run_52_85_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_15_0 : PLift (rest 54 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_15_0 : rest 54 15 0 = true := vizMemCalc_run_54_15_0.down
theorem row_54_15 : Rows 54 15 16 := single run_54_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_29_0 : PLift (cut 54 29 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_29_0 : cut 54 29 0 13 = true := vizMemCalc_run_54_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_29_1 : PLift (cut 54 29 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_29_1 : cut 54 29 13 4 = true := vizMemCalc_run_54_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_29_2 : PLift (cut 54 29 17 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_29_2 : cut 54 29 17 4 = true := vizMemCalc_run_54_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_29_3 : PLift (rest 54 29 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_29_3 : rest 54 29 21 = true := vizMemCalc_run_54_29_3.down
theorem row_54_29 : Rows 54 29 30 := single (bind run_54_29_0 (bind run_54_29_1 (bind run_54_29_2 run_54_29_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_12_0 : PLift (cut 55 12 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_12_0 : cut 55 12 0 12 = true := vizMemCalc_run_55_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_12_1 : PLift (rest 55 12 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_12_1 : rest 55 12 12 = true := vizMemCalc_run_55_12_1.down
theorem row_55_12 : Rows 55 12 13 := single (bind run_55_12_0 run_55_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_55_0 : PLift (cut 58 55 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_55_0 : cut 58 55 0 33 = true := vizMemCalc_run_58_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_55_1 : PLift (rest 58 55 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_55_1 : rest 58 55 33 = true := vizMemCalc_run_58_55_1.down
theorem row_58_55 : Rows 58 55 56 := single (bind run_58_55_0 run_58_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_55_0 : PLift (cut 59 55 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_55_0 : cut 59 55 0 24 = true := vizMemCalc_run_59_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_55_1 : PLift (rest 59 55 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_55_1 : rest 59 55 24 = true := vizMemCalc_run_59_55_1.down
theorem row_59_55 : Rows 59 55 56 := single (bind run_59_55_0 run_59_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_81_0 : PLift (cut 59 81 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_81_0 : cut 59 81 0 25 = true := vizMemCalc_run_59_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_81_1 : PLift (rest 59 81 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_81_1 : rest 59 81 25 = true := vizMemCalc_run_59_81_1.down
theorem row_59_81 : Rows 59 81 82 := single (bind run_59_81_0 run_59_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_10 : PLift (many 60 10 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_10 : many 60 10 6 = true := vizMemCalc_run_60_10.down
theorem row_60_10 : Rows 60 10 16 := block run_60_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_2 : PLift (many 62 2 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_2 : many 62 2 3 = true := vizMemCalc_run_62_2.down
theorem row_62_2 : Rows 62 2 5 := block run_62_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_46_0 : PLift (cut 63 46 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_46_0 : cut 63 46 0 8 = true := vizMemCalc_run_63_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_46_1 : PLift (rest 63 46 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_46_1 : rest 63 46 8 = true := vizMemCalc_run_63_46_1.down
theorem row_63_46 : Rows 63 46 47 := single (bind run_63_46_0 run_63_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_15_0 : PLift (rest 69 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_15_0 : rest 69 15 0 = true := vizMemCalc_run_69_15_0.down
theorem row_69_15 : Rows 69 15 16 := single run_69_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_60_0 : PLift (cut 69 60 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_60_0 : cut 69 60 0 11 = true := vizMemCalc_run_69_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_60_1 : PLift (cut 69 60 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_60_1 : cut 69 60 11 7 = true := vizMemCalc_run_69_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_60_2 : PLift (cut 69 60 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_60_2 : cut 69 60 18 6 = true := vizMemCalc_run_69_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_60_3 : PLift (cut 69 60 24 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_60_3 : cut 69 60 24 8 = true := vizMemCalc_run_69_60_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_60_4 : PLift (rest 69 60 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_60_4 : rest 69 60 32 = true := vizMemCalc_run_69_60_4.down
theorem row_69_60 : Rows 69 60 61 := single (bind run_69_60_0 (bind run_69_60_1 (bind run_69_60_2 (bind run_69_60_3 run_69_60_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_9_0 : PLift (rest 70 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_9_0 : rest 70 9 0 = true := vizMemCalc_run_70_9_0.down
theorem row_70_9 : Rows 70 9 10 := single run_70_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_108_0 : PLift (rest 70 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_108_0 : rest 70 108 0 = true := vizMemCalc_run_70_108_0.down
theorem row_70_108 : Rows 70 108 109 := single run_70_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_54_0 : PLift (cut 72 54 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_54_0 : cut 72 54 0 35 = true := vizMemCalc_run_72_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_54_1 : PLift (rest 72 54 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_54_1 : rest 72 54 35 = true := vizMemCalc_run_72_54_1.down
theorem row_72_54 : Rows 72 54 55 := single (bind run_72_54_0 run_72_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_65_0 : PLift (cut 72 65 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_65_0 : cut 72 65 0 12 = true := vizMemCalc_run_72_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_65_1 : PLift (rest 72 65 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_65_1 : rest 72 65 12 = true := vizMemCalc_run_72_65_1.down
theorem row_72_65 : Rows 72 65 66 := single (bind run_72_65_0 run_72_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_24_0 : PLift (cut 73 24 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_24_0 : cut 73 24 0 33 = true := vizMemCalc_run_73_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_24_1 : PLift (rest 73 24 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_24_1 : rest 73 24 33 = true := vizMemCalc_run_73_24_1.down
theorem row_73_24 : Rows 73 24 25 := single (bind run_73_24_0 run_73_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_21_0 : PLift (cut 74 21 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_21_0 : cut 74 21 0 23 = true := vizMemCalc_run_74_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_21_1 : PLift (cut 74 21 23 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_21_1 : cut 74 21 23 22 = true := vizMemCalc_run_74_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_21_2 : PLift (rest 74 21 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_21_2 : rest 74 21 45 = true := vizMemCalc_run_74_21_2.down
theorem row_74_21 : Rows 74 21 22 := single (bind run_74_21_0 (bind run_74_21_1 run_74_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_136_0 : PLift (rest 74 136 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_136_0 : rest 74 136 0 = true := vizMemCalc_run_74_136_0.down
theorem row_74_136 : Rows 74 136 137 := single run_74_136_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_46_0 : PLift (cut 75 46 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_46_0 : cut 75 46 0 27 = true := vizMemCalc_run_75_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_46_1 : PLift (rest 75 46 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_46_1 : rest 75 46 27 = true := vizMemCalc_run_75_46_1.down
theorem row_75_46 : Rows 75 46 47 := single (bind run_75_46_0 run_75_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_37_0 : PLift (cut 76 37 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_37_0 : cut 76 37 0 24 = true := vizMemCalc_run_76_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_37_1 : PLift (cut 76 37 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_37_1 : cut 76 37 24 6 = true := vizMemCalc_run_76_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_37_2 : PLift (cut 76 37 30 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_37_2 : cut 76 37 30 13 = true := vizMemCalc_run_76_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_37_3 : PLift (rest 76 37 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_37_3 : rest 76 37 43 = true := vizMemCalc_run_76_37_3.down
theorem row_76_37 : Rows 76 37 38 := single (bind run_76_37_0 (bind run_76_37_1 (bind run_76_37_2 run_76_37_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_67_0 : PLift (cut 76 67 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_67_0 : cut 76 67 0 15 = true := vizMemCalc_run_76_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_67_1 : PLift (rest 76 67 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_67_1 : rest 76 67 15 = true := vizMemCalc_run_76_67_1.down
theorem row_76_67 : Rows 76 67 68 := single (bind run_76_67_0 run_76_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_98_0 : PLift (cut 76 98 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_98_0 : cut 76 98 0 9 = true := vizMemCalc_run_76_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_98_1 : PLift (cut 76 98 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_98_1 : cut 76 98 9 3 = true := vizMemCalc_run_76_98_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_98_2 : PLift (cut 76 98 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_98_2 : cut 76 98 12 11 = true := vizMemCalc_run_76_98_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_98_3 : PLift (cut 76 98 23 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_98_3 : cut 76 98 23 7 = true := vizMemCalc_run_76_98_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_98_4 : PLift (rest 76 98 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_98_4 : rest 76 98 30 = true := vizMemCalc_run_76_98_4.down
theorem row_76_98 : Rows 76 98 99 := single (bind run_76_98_0 (bind run_76_98_1 (bind run_76_98_2 (bind run_76_98_3 run_76_98_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_113 : PLift (many 76 113 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_76_113 : many 76 113 2 = true := vizMemCalc_run_76_113.down
theorem row_76_113 : Rows 76 113 115 := block run_76_113

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_0_0 : PLift (rest 77 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_0_0 : rest 77 0 0 = true := vizMemCalc_run_77_0_0.down
theorem row_77_0 : Rows 77 0 1 := single run_77_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_4_0 : PLift (rest 77 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_4_0 : rest 77 4 0 = true := vizMemCalc_run_77_4_0.down
theorem row_77_4 : Rows 77 4 5 := single run_77_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_58_0 : PLift (cut 80 58 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_58_0 : cut 80 58 0 18 = true := vizMemCalc_run_80_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_58_1 : PLift (cut 80 58 18 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_58_1 : cut 80 58 18 10 = true := vizMemCalc_run_80_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_58_2 : PLift (rest 80 58 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_58_2 : rest 80 58 28 = true := vizMemCalc_run_80_58_2.down
theorem row_80_58 : Rows 80 58 59 := single (bind run_80_58_0 (bind run_80_58_1 run_80_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_85_0 : PLift (cut 80 85 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_85_0 : cut 80 85 0 15 = true := vizMemCalc_run_80_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_85_1 : PLift (cut 80 85 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_85_1 : cut 80 85 15 7 = true := vizMemCalc_run_80_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_85_2 : PLift (cut 80 85 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_85_2 : cut 80 85 22 4 = true := vizMemCalc_run_80_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_85_3 : PLift (rest 80 85 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_85_3 : rest 80 85 26 = true := vizMemCalc_run_80_85_3.down
theorem row_80_85 : Rows 80 85 86 := single (bind run_80_85_0 (bind run_80_85_1 (bind run_80_85_2 run_80_85_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_12_0 : PLift (cut 82 12 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_12_0 : cut 82 12 0 20 = true := vizMemCalc_run_82_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_12_1 : PLift (rest 82 12 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_12_1 : rest 82 12 20 = true := vizMemCalc_run_82_12_1.down
theorem row_82_12 : Rows 82 12 13 := single (bind run_82_12_0 run_82_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_23_0 : PLift (cut 82 23 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_23_0 : cut 82 23 0 12 = true := vizMemCalc_run_82_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_23_1 : PLift (cut 82 23 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_23_1 : cut 82 23 12 9 = true := vizMemCalc_run_82_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_23_2 : PLift (cut 82 23 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_23_2 : cut 82 23 21 3 = true := vizMemCalc_run_82_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_23_3 : PLift (rest 82 23 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_23_3 : rest 82 23 24 = true := vizMemCalc_run_82_23_3.down
theorem row_82_23 : Rows 82 23 24 := single (bind run_82_23_0 (bind run_82_23_1 (bind run_82_23_2 run_82_23_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_42_0 : PLift (rest 84 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_42_0 : rest 84 42 0 = true := vizMemCalc_run_84_42_0.down
theorem row_84_42 : Rows 84 42 43 := single run_84_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_63_0 : PLift (cut 84 63 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_63_0 : cut 84 63 0 16 = true := vizMemCalc_run_84_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_63_1 : PLift (cut 84 63 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_63_1 : cut 84 63 16 4 = true := vizMemCalc_run_84_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_63_2 : PLift (rest 84 63 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_63_2 : rest 84 63 20 = true := vizMemCalc_run_84_63_2.down
theorem row_84_63 : Rows 84 63 64 := single (bind run_84_63_0 (bind run_84_63_1 run_84_63_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_97_0 : PLift (rest 84 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_97_0 : rest 84 97 0 = true := vizMemCalc_run_84_97_0.down
theorem row_84_97 : Rows 84 97 98 := single run_84_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_24_0 : PLift (rest 85 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_24_0 : rest 85 24 0 = true := vizMemCalc_run_85_24_0.down
theorem row_85_24 : Rows 85 24 25 := single run_85_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_40_0 : PLift (rest 85 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_40_0 : rest 85 40 0 = true := vizMemCalc_run_85_40_0.down
theorem row_85_40 : Rows 85 40 41 := single run_85_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_58_0 : PLift (rest 86 58 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_58_0 : rest 86 58 0 = true := vizMemCalc_run_86_58_0.down
theorem row_86_58 : Rows 86 58 59 := single run_86_58_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_6_0 : PLift (rest 87 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_6_0 : rest 87 6 0 = true := vizMemCalc_run_87_6_0.down
theorem row_87_6 : Rows 87 6 7 := single run_87_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_9_0 : PLift (cut 87 9 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_9_0 : cut 87 9 0 13 = true := vizMemCalc_run_87_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_9_1 : PLift (rest 87 9 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_9_1 : rest 87 9 13 = true := vizMemCalc_run_87_9_1.down
theorem row_87_9 : Rows 87 9 10 := single (bind run_87_9_0 run_87_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_78_0 : PLift (cut 88 78 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_78_0 : cut 88 78 0 26 = true := vizMemCalc_run_88_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_78_1 : PLift (rest 88 78 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_78_1 : rest 88 78 26 = true := vizMemCalc_run_88_78_1.down
theorem row_88_78 : Rows 88 78 79 := single (bind run_88_78_0 run_88_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_87_0 : PLift (cut 88 87 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_87_0 : cut 88 87 0 11 = true := vizMemCalc_run_88_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_87_1 : PLift (cut 88 87 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_87_1 : cut 88 87 11 9 = true := vizMemCalc_run_88_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_87_2 : PLift (rest 88 87 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_87_2 : rest 88 87 20 = true := vizMemCalc_run_88_87_2.down
theorem row_88_87 : Rows 88 87 88 := single (bind run_88_87_0 (bind run_88_87_1 run_88_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_92_0 : PLift (cut 88 92 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_92_0 : cut 88 92 0 7 = true := vizMemCalc_run_88_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_92_1 : PLift (rest 88 92 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_92_1 : rest 88 92 7 = true := vizMemCalc_run_88_92_1.down
theorem row_88_92 : Rows 88 92 93 := single (bind run_88_92_0 run_88_92_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_31_0 : PLift (cut 89 31 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_31_0 : cut 89 31 0 16 = true := vizMemCalc_run_89_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_31_1 : PLift (cut 89 31 16 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_31_1 : cut 89 31 16 12 = true := vizMemCalc_run_89_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_31_2 : PLift (rest 89 31 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_31_2 : rest 89 31 28 = true := vizMemCalc_run_89_31_2.down
theorem row_89_31 : Rows 89 31 32 := single (bind run_89_31_0 (bind run_89_31_1 run_89_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_84_0 : PLift (cut 90 84 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_84_0 : cut 90 84 0 20 = true := vizMemCalc_run_90_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_84_1 : PLift (rest 90 84 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_84_1 : rest 90 84 20 = true := vizMemCalc_run_90_84_1.down
theorem row_90_84 : Rows 90 84 85 := single (bind run_90_84_0 run_90_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_93_0 : PLift (cut 90 93 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_93_0 : cut 90 93 0 18 = true := vizMemCalc_run_90_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_93_1 : PLift (cut 90 93 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_93_1 : cut 90 93 18 6 = true := vizMemCalc_run_90_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_93_2 : PLift (rest 90 93 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_93_2 : rest 90 93 24 = true := vizMemCalc_run_90_93_2.down
theorem row_90_93 : Rows 90 93 94 := single (bind run_90_93_0 (bind run_90_93_1 run_90_93_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_58_0 : PLift (cut 97 58 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_58_0 : cut 97 58 0 18 = true := vizMemCalc_run_97_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_58_1 : PLift (cut 97 58 18 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_58_1 : cut 97 58 18 13 = true := vizMemCalc_run_97_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_58_2 : PLift (rest 97 58 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_58_2 : rest 97 58 31 = true := vizMemCalc_run_97_58_2.down
theorem row_97_58 : Rows 97 58 59 := single (bind run_97_58_0 (bind run_97_58_1 run_97_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_61_0 : PLift (cut 97 61 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_61_0 : cut 97 61 0 10 = true := vizMemCalc_run_97_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_61_1 : PLift (cut 97 61 10 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_61_1 : cut 97 61 10 20 = true := vizMemCalc_run_97_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_61_2 : PLift (rest 97 61 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_61_2 : rest 97 61 30 = true := vizMemCalc_run_97_61_2.down
theorem row_97_61 : Rows 97 61 62 := single (bind run_97_61_0 (bind run_97_61_1 run_97_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_70_0 : PLift (rest 102 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_70_0 : rest 102 70 0 = true := vizMemCalc_run_102_70_0.down
theorem row_102_70 : Rows 102 70 71 := single run_102_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_118_0 : PLift (cut 102 118 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_118_0 : cut 102 118 0 4 = true := vizMemCalc_run_102_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_118_1 : PLift (cut 102 118 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_118_1 : cut 102 118 4 1 = true := vizMemCalc_run_102_118_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_118_2 : PLift (cut 102 118 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_118_2 : cut 102 118 5 6 = true := vizMemCalc_run_102_118_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_118_3 : PLift (rest 102 118 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_118_3 : rest 102 118 11 = true := vizMemCalc_run_102_118_3.down
theorem row_102_118 : Rows 102 118 119 := single (bind run_102_118_0 (bind run_102_118_1 (bind run_102_118_2 run_102_118_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_23_0 : PLift (cut 109 23 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_23_0 : cut 109 23 0 8 = true := vizMemCalc_run_109_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_23_1 : PLift (rest 109 23 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_23_1 : rest 109 23 8 = true := vizMemCalc_run_109_23_1.down
theorem row_109_23 : Rows 109 23 24 := single (bind run_109_23_0 run_109_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_63 : PLift (many 109 63 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_63 : many 109 63 2 = true := vizMemCalc_run_109_63.down
theorem row_109_63 : Rows 109 63 65 := block run_109_63

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_30_0 : PLift (cut 118 30 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_30_0 : cut 118 30 0 26 = true := vizMemCalc_run_118_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_30_1 : PLift (rest 118 30 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_30_1 : rest 118 30 26 = true := vizMemCalc_run_118_30_1.down
theorem row_118_30 : Rows 118 30 31 := single (bind run_118_30_0 run_118_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_51_0 : PLift (cut 119 51 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_51_0 : cut 119 51 0 20 = true := vizMemCalc_run_119_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_51_1 : PLift (cut 119 51 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_51_1 : cut 119 51 20 7 = true := vizMemCalc_run_119_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_51_2 : PLift (cut 119 51 27 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_51_2 : cut 119 51 27 3 = true := vizMemCalc_run_119_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_51_3 : PLift (rest 119 51 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_51_3 : rest 119 51 30 = true := vizMemCalc_run_119_51_3.down
theorem row_119_51 : Rows 119 51 52 := single (bind run_119_51_0 (bind run_119_51_1 (bind run_119_51_2 run_119_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_0 : PLift (cut 119 55 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_0 : cut 119 55 0 2 = true := vizMemCalc_run_119_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_1 : PLift (cut 119 55 2 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_1 : cut 119 55 2 5 = true := vizMemCalc_run_119_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_2 : PLift (cut 119 55 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_2 : cut 119 55 7 6 = true := vizMemCalc_run_119_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_3 : PLift (cut 119 55 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_3 : cut 119 55 13 5 = true := vizMemCalc_run_119_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_4 : PLift (cut 119 55 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_4 : cut 119 55 18 2 = true := vizMemCalc_run_119_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_5 : PLift (cut 119 55 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_5 : cut 119 55 20 5 = true := vizMemCalc_run_119_55_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_6 : PLift (cut 119 55 25 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_6 : cut 119 55 25 5 = true := vizMemCalc_run_119_55_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_7 : PLift (cut 119 55 30 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_7 : cut 119 55 30 6 = true := vizMemCalc_run_119_55_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_8 : PLift (cut 119 55 36 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_8 : cut 119 55 36 2 = true := vizMemCalc_run_119_55_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_9 : PLift (cut 119 55 38 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_55_9 : cut 119 55 38 1 = true := vizMemCalc_run_119_55_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_55_10 : PLift (rest 119 55 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_55_10 : rest 119 55 39 = true := vizMemCalc_run_119_55_10.down
theorem row_119_55 : Rows 119 55 56 := single (bind run_119_55_0 (bind run_119_55_1 (bind run_119_55_2 (bind run_119_55_3 (bind run_119_55_4 (bind run_119_55_5 (bind run_119_55_6 (bind run_119_55_7 (bind run_119_55_8 (bind run_119_55_9 run_119_55_10))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_85_0 : PLift (rest 122 85 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_85_0 : rest 122 85 0 = true := vizMemCalc_run_122_85_0.down
theorem row_122_85 : Rows 122 85 86 := single run_122_85_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_32_0 : PLift (cut 126 32 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_32_0 : cut 126 32 0 6 = true := vizMemCalc_run_126_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_32_1 : PLift (cut 126 32 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_32_1 : cut 126 32 6 3 = true := vizMemCalc_run_126_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_32_2 : PLift (cut 126 32 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_32_2 : cut 126 32 9 6 = true := vizMemCalc_run_126_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_32_3 : PLift (rest 126 32 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_32_3 : rest 126 32 15 = true := vizMemCalc_run_126_32_3.down
theorem row_126_32 : Rows 126 32 33 := single (bind run_126_32_0 (bind run_126_32_1 (bind run_126_32_2 run_126_32_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_44_0 : PLift (cut 128 44 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_44_0 : cut 128 44 0 9 = true := vizMemCalc_run_128_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_44_1 : PLift (rest 128 44 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_44_1 : rest 128 44 9 = true := vizMemCalc_run_128_44_1.down
theorem row_128_44 : Rows 128 44 45 := single (bind run_128_44_0 run_128_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_14_0 : PLift (cut 129 14 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_14_0 : cut 129 14 0 7 = true := vizMemCalc_run_129_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_14_1 : PLift (cut 129 14 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_14_1 : cut 129 14 7 7 = true := vizMemCalc_run_129_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_14_2 : PLift (cut 129 14 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_14_2 : cut 129 14 14 1 = true := vizMemCalc_run_129_14_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_14_3 : PLift (cut 129 14 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_14_3 : cut 129 14 15 7 = true := vizMemCalc_run_129_14_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_14_4 : PLift (cut 129 14 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_14_4 : cut 129 14 22 4 = true := vizMemCalc_run_129_14_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_14_5 : PLift (cut 129 14 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_14_5 : cut 129 14 26 10 = true := vizMemCalc_run_129_14_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_14_6 : PLift (rest 129 14 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_14_6 : rest 129 14 36 = true := vizMemCalc_run_129_14_6.down
theorem row_129_14 : Rows 129 14 15 := single (bind run_129_14_0 (bind run_129_14_1 (bind run_129_14_2 (bind run_129_14_3 (bind run_129_14_4 (bind run_129_14_5 run_129_14_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_96 : PLift (many 129 96 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_129_96 : many 129 96 2 = true := vizMemCalc_run_129_96.down
theorem row_129_96 : Rows 129 96 98 := block run_129_96


end KTen.SupportBatch
