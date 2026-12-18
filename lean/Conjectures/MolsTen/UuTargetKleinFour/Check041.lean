import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_30 : PLift (many 16 30 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_16_30 : many 16 30 11 = true := vizMemCalc_run_16_30.down
theorem row_16_30 : Rows 16 30 41 := block run_16_30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_10 : PLift (many 23 10 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_10 : many 23 10 5 = true := vizMemCalc_run_23_10.down
theorem row_23_10 : Rows 23 10 15 := block run_23_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_16_0 : PLift (cut 28 16 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_16_0 : cut 28 16 0 19 = true := vizMemCalc_run_28_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_16_1 : PLift (cut 28 16 19 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_16_1 : cut 28 16 19 11 = true := vizMemCalc_run_28_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_16_2 : PLift (rest 28 16 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_16_2 : rest 28 16 30 = true := vizMemCalc_run_28_16_2.down
theorem row_28_16 : Rows 28 16 17 := single (bind run_28_16_0 (bind run_28_16_1 run_28_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_62_0 : PLift (cut 28 62 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_62_0 : cut 28 62 0 7 = true := vizMemCalc_run_28_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_62_1 : PLift (rest 28 62 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_62_1 : rest 28 62 7 = true := vizMemCalc_run_28_62_1.down
theorem row_28_62 : Rows 28 62 63 := single (bind run_28_62_0 run_28_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_30_0 : PLift (rest 37 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_30_0 : rest 37 30 0 = true := vizMemCalc_run_37_30_0.down
theorem row_37_30 : Rows 37 30 31 := single run_37_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_54 : PLift (many 37 54 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_54 : many 37 54 4 = true := vizMemCalc_run_37_54.down
theorem row_37_54 : Rows 37 54 58 := block run_37_54

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_21 : PLift (many 40 21 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_40_21 : many 40 21 9 = true := vizMemCalc_run_40_21.down
theorem row_40_21 : Rows 40 21 30 := block run_40_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_4 : PLift (many 44 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_4 : many 44 4 2 = true := vizMemCalc_run_44_4.down
theorem row_44_4 : Rows 44 4 6 := block run_44_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_35_0 : PLift (rest 46 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_35_0 : rest 46 35 0 = true := vizMemCalc_run_46_35_0.down
theorem row_46_35 : Rows 46 35 36 := single run_46_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_39_0 : PLift (cut 48 39 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_39_0 : cut 48 39 0 22 = true := vizMemCalc_run_48_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_39_1 : PLift (rest 48 39 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_39_1 : rest 48 39 22 = true := vizMemCalc_run_48_39_1.down
theorem row_48_39 : Rows 48 39 40 := single (bind run_48_39_0 run_48_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_27_0 : PLift (cut 49 27 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_27_0 : cut 49 27 0 15 = true := vizMemCalc_run_49_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_27_1 : PLift (cut 49 27 15 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_27_1 : cut 49 27 15 19 = true := vizMemCalc_run_49_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_27_2 : PLift (rest 49 27 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_27_2 : rest 49 27 34 = true := vizMemCalc_run_49_27_2.down
theorem row_49_27 : Rows 49 27 28 := single (bind run_49_27_0 (bind run_49_27_1 run_49_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_37_0 : PLift (cut 49 37 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_37_0 : cut 49 37 0 18 = true := vizMemCalc_run_49_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_37_1 : PLift (rest 49 37 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_37_1 : rest 49 37 18 = true := vizMemCalc_run_49_37_1.down
theorem row_49_37 : Rows 49 37 38 := single (bind run_49_37_0 run_49_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_19 : PLift (many 50 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_50_19 : many 50 19 2 = true := vizMemCalc_run_50_19.down
theorem row_50_19 : Rows 50 19 21 := block run_50_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_21_0 : PLift (cut 51 21 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_21_0 : cut 51 21 0 23 = true := vizMemCalc_run_51_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_21_1 : PLift (cut 51 21 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_21_1 : cut 51 21 23 11 = true := vizMemCalc_run_51_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_21_2 : PLift (rest 51 21 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_21_2 : rest 51 21 34 = true := vizMemCalc_run_51_21_2.down
theorem row_51_21 : Rows 51 21 22 := single (bind run_51_21_0 (bind run_51_21_1 run_51_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_34_0 : PLift (cut 51 34 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_34_0 : cut 51 34 0 17 = true := vizMemCalc_run_51_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_34_1 : PLift (cut 51 34 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_34_1 : cut 51 34 17 6 = true := vizMemCalc_run_51_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_34_2 : PLift (cut 51 34 23 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_34_2 : cut 51 34 23 7 = true := vizMemCalc_run_51_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_34_3 : PLift (rest 51 34 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_34_3 : rest 51 34 30 = true := vizMemCalc_run_51_34_3.down
theorem row_51_34 : Rows 51 34 35 := single (bind run_51_34_0 (bind run_51_34_1 (bind run_51_34_2 run_51_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_29_0 : PLift (cut 52 29 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_29_0 : cut 52 29 0 24 = true := vizMemCalc_run_52_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_29_1 : PLift (cut 52 29 24 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_29_1 : cut 52 29 24 3 = true := vizMemCalc_run_52_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_29_2 : PLift (cut 52 29 27 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_29_2 : cut 52 29 27 14 = true := vizMemCalc_run_52_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_29_3 : PLift (rest 52 29 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_29_3 : rest 52 29 41 = true := vizMemCalc_run_52_29_3.down
theorem row_52_29 : Rows 52 29 30 := single (bind run_52_29_0 (bind run_52_29_1 (bind run_52_29_2 run_52_29_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_112_0 : PLift (cut 52 112 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_112_0 : cut 52 112 0 7 = true := vizMemCalc_run_52_112_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_112_1 : PLift (rest 52 112 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_112_1 : rest 52 112 7 = true := vizMemCalc_run_52_112_1.down
theorem row_52_112 : Rows 52 112 113 := single (bind run_52_112_0 run_52_112_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_124_0 : PLift (cut 52 124 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_124_0 : cut 52 124 0 11 = true := vizMemCalc_run_52_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_124_1 : PLift (rest 52 124 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_124_1 : rest 52 124 11 = true := vizMemCalc_run_52_124_1.down
theorem row_52_124 : Rows 52 124 125 := single (bind run_52_124_0 run_52_124_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_103_0 : PLift (rest 54 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_103_0 : rest 54 103 0 = true := vizMemCalc_run_54_103_0.down
theorem row_54_103 : Rows 54 103 104 := single run_54_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_7_0 : PLift (cut 55 7 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_7_0 : cut 55 7 0 13 = true := vizMemCalc_run_55_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_7_1 : PLift (rest 55 7 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_7_1 : rest 55 7 13 = true := vizMemCalc_run_55_7_1.down
theorem row_55_7 : Rows 55 7 8 := single (bind run_55_7_0 run_55_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_14_0 : PLift (cut 55 14 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_14_0 : cut 55 14 0 17 = true := vizMemCalc_run_55_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_14_1 : PLift (rest 55 14 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_14_1 : rest 55 14 17 = true := vizMemCalc_run_55_14_1.down
theorem row_55_14 : Rows 55 14 15 := single (bind run_55_14_0 run_55_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_91 : PLift (many 55 91 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_91 : many 55 91 4 = true := vizMemCalc_run_55_91.down
theorem row_55_91 : Rows 55 91 95 := block run_55_91

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_28_0 : PLift (cut 58 28 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_28_0 : cut 58 28 0 38 = true := vizMemCalc_run_58_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_28_1 : PLift (rest 58 28 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_28_1 : rest 58 28 38 = true := vizMemCalc_run_58_28_1.down
theorem row_58_28 : Rows 58 28 29 := single (bind run_58_28_0 run_58_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_66_0 : PLift (rest 58 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_66_0 : rest 58 66 0 = true := vizMemCalc_run_58_66_0.down
theorem row_58_66 : Rows 58 66 67 := single run_58_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_112_0 : PLift (rest 58 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_112_0 : rest 58 112 0 = true := vizMemCalc_run_58_112_0.down
theorem row_58_112 : Rows 58 112 113 := single run_58_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_22_0 : PLift (cut 59 22 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_22_0 : cut 59 22 0 28 = true := vizMemCalc_run_59_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_22_1 : PLift (cut 59 22 28 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_22_1 : cut 59 22 28 8 = true := vizMemCalc_run_59_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_22_2 : PLift (cut 59 22 36 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_22_2 : cut 59 22 36 1 = true := vizMemCalc_run_59_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_22_3 : PLift (rest 59 22 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_22_3 : rest 59 22 37 = true := vizMemCalc_run_59_22_3.down
theorem row_59_22 : Rows 59 22 23 := single (bind run_59_22_0 (bind run_59_22_1 (bind run_59_22_2 run_59_22_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_110_0 : PLift (cut 59 110 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_110_0 : cut 59 110 0 8 = true := vizMemCalc_run_59_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_110_1 : PLift (cut 59 110 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_110_1 : cut 59 110 8 3 = true := vizMemCalc_run_59_110_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_110_2 : PLift (rest 59 110 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_110_2 : rest 59 110 11 = true := vizMemCalc_run_59_110_2.down
theorem row_59_110 : Rows 59 110 111 := single (bind run_59_110_0 (bind run_59_110_1 run_59_110_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_0 : PLift (many 61 0 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_0 : many 61 0 8 = true := vizMemCalc_run_61_0.down
theorem row_61_0 : Rows 61 0 8 := block run_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_36 : PLift (many 61 36 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_36 : many 61 36 9 = true := vizMemCalc_run_61_36.down
theorem row_61_36 : Rows 61 36 45 := block run_61_36

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_63_0 : PLift (cut 63 63 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_63_0 : cut 63 63 0 3 = true := vizMemCalc_run_63_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_63_1 : PLift (cut 63 63 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_63_1 : cut 63 63 3 1 = true := vizMemCalc_run_63_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_63_2 : PLift (cut 63 63 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_63_2 : cut 63 63 4 3 = true := vizMemCalc_run_63_63_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_63_3 : PLift (rest 63 63 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_63_3 : rest 63 63 7 = true := vizMemCalc_run_63_63_3.down
theorem row_63_63 : Rows 63 63 64 := single (bind run_63_63_0 (bind run_63_63_1 (bind run_63_63_2 run_63_63_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_8 : PLift (many 67 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_8 : many 67 8 2 = true := vizMemCalc_run_67_8.down
theorem row_67_8 : Rows 67 8 10 := block run_67_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_19_0 : PLift (cut 69 19 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_19_0 : cut 69 19 0 10 = true := vizMemCalc_run_69_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_19_1 : PLift (rest 69 19 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_19_1 : rest 69 19 10 = true := vizMemCalc_run_69_19_1.down
theorem row_69_19 : Rows 69 19 20 := single (bind run_69_19_0 run_69_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_48_0 : PLift (cut 69 48 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_48_0 : cut 69 48 0 22 = true := vizMemCalc_run_69_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_48_1 : PLift (rest 69 48 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_48_1 : rest 69 48 22 = true := vizMemCalc_run_69_48_1.down
theorem row_69_48 : Rows 69 48 49 := single (bind run_69_48_0 run_69_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_37_0 : PLift (cut 70 37 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_37_0 : cut 70 37 0 18 = true := vizMemCalc_run_70_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_37_1 : PLift (cut 70 37 18 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_37_1 : cut 70 37 18 13 = true := vizMemCalc_run_70_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_37_2 : PLift (rest 70 37 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_37_2 : rest 70 37 31 = true := vizMemCalc_run_70_37_2.down
theorem row_70_37 : Rows 70 37 38 := single (bind run_70_37_0 (bind run_70_37_1 run_70_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_4_0 : PLift (rest 72 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_4_0 : rest 72 4 0 = true := vizMemCalc_run_72_4_0.down
theorem row_72_4 : Rows 72 4 5 := single run_72_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_5 : PLift (many 72 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_5 : many 72 5 2 = true := vizMemCalc_run_72_5.down
theorem row_72_5 : Rows 72 5 7 := block run_72_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_35_0 : PLift (cut 75 35 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_35_0 : cut 75 35 0 20 = true := vizMemCalc_run_75_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_35_1 : PLift (cut 75 35 20 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_35_1 : cut 75 35 20 11 = true := vizMemCalc_run_75_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_35_2 : PLift (cut 75 35 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_35_2 : cut 75 35 31 4 = true := vizMemCalc_run_75_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_35_3 : PLift (rest 75 35 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_35_3 : rest 75 35 35 = true := vizMemCalc_run_75_35_3.down
theorem row_75_35 : Rows 75 35 36 := single (bind run_75_35_0 (bind run_75_35_1 (bind run_75_35_2 run_75_35_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_78_0 : PLift (cut 75 78 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_78_0 : cut 75 78 0 11 = true := vizMemCalc_run_75_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_78_1 : PLift (cut 75 78 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_78_1 : cut 75 78 11 7 = true := vizMemCalc_run_75_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_78_2 : PLift (rest 75 78 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_78_2 : rest 75 78 18 = true := vizMemCalc_run_75_78_2.down
theorem row_75_78 : Rows 75 78 79 := single (bind run_75_78_0 (bind run_75_78_1 run_75_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_100_0 : PLift (rest 75 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_100_0 : rest 75 100 0 = true := vizMemCalc_run_75_100_0.down
theorem row_75_100 : Rows 75 100 101 := single run_75_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_28_0 : PLift (rest 77 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_28_0 : rest 77 28 0 = true := vizMemCalc_run_77_28_0.down
theorem row_77_28 : Rows 77 28 29 := single run_77_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_41_0 : PLift (cut 80 41 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_41_0 : cut 80 41 0 12 = true := vizMemCalc_run_80_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_41_1 : PLift (rest 80 41 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_41_1 : rest 80 41 12 = true := vizMemCalc_run_80_41_1.down
theorem row_80_41 : Rows 80 41 42 := single (bind run_80_41_0 run_80_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_89 : PLift (many 80 89 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_89 : many 80 89 2 = true := vizMemCalc_run_80_89.down
theorem row_80_89 : Rows 80 89 91 := block run_80_89

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_51_0 : PLift (cut 81 51 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_51_0 : cut 81 51 0 10 = true := vizMemCalc_run_81_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_51_1 : PLift (cut 81 51 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_51_1 : cut 81 51 10 5 = true := vizMemCalc_run_81_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_51_2 : PLift (rest 81 51 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_51_2 : rest 81 51 15 = true := vizMemCalc_run_81_51_2.down
theorem row_81_51 : Rows 81 51 52 := single (bind run_81_51_0 (bind run_81_51_1 run_81_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_39_0 : PLift (cut 82 39 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_39_0 : cut 82 39 0 9 = true := vizMemCalc_run_82_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_39_1 : PLift (cut 82 39 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_39_1 : cut 82 39 9 12 = true := vizMemCalc_run_82_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_39_2 : PLift (cut 82 39 21 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_39_2 : cut 82 39 21 10 = true := vizMemCalc_run_82_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_39_3 : PLift (rest 82 39 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_39_3 : rest 82 39 31 = true := vizMemCalc_run_82_39_3.down
theorem row_82_39 : Rows 82 39 40 := single (bind run_82_39_0 (bind run_82_39_1 (bind run_82_39_2 run_82_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_43_0 : PLift (cut 82 43 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_43_0 : cut 82 43 0 11 = true := vizMemCalc_run_82_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_43_1 : PLift (cut 82 43 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_43_1 : cut 82 43 11 5 = true := vizMemCalc_run_82_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_43_2 : PLift (cut 82 43 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_43_2 : cut 82 43 16 5 = true := vizMemCalc_run_82_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_43_3 : PLift (cut 82 43 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_43_3 : cut 82 43 21 4 = true := vizMemCalc_run_82_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_43_4 : PLift (cut 82 43 25 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_43_4 : cut 82 43 25 5 = true := vizMemCalc_run_82_43_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_43_5 : PLift (cut 82 43 30 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_43_5 : cut 82 43 30 4 = true := vizMemCalc_run_82_43_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_43_6 : PLift (rest 82 43 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_43_6 : rest 82 43 34 = true := vizMemCalc_run_82_43_6.down
theorem row_82_43 : Rows 82 43 44 := single (bind run_82_43_0 (bind run_82_43_1 (bind run_82_43_2 (bind run_82_43_3 (bind run_82_43_4 (bind run_82_43_5 run_82_43_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_91 : PLift (many 82 91 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_82_91 : many 82 91 5 = true := vizMemCalc_run_82_91.down
theorem row_82_91 : Rows 82 91 96 := block run_82_91

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_9_0 : PLift (cut 86 9 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_9_0 : cut 86 9 0 3 = true := vizMemCalc_run_86_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_9_1 : PLift (rest 86 9 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_9_1 : rest 86 9 3 = true := vizMemCalc_run_86_9_1.down
theorem row_86_9 : Rows 86 9 10 := single (bind run_86_9_0 run_86_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_0 : PLift (cut 88 32 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_32_0 : cut 88 32 0 10 = true := vizMemCalc_run_88_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_1 : PLift (cut 88 32 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_32_1 : cut 88 32 10 5 = true := vizMemCalc_run_88_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_2 : PLift (cut 88 32 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_32_2 : cut 88 32 15 5 = true := vizMemCalc_run_88_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_3 : PLift (cut 88 32 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_32_3 : cut 88 32 20 7 = true := vizMemCalc_run_88_32_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_4 : PLift (cut 88 32 27 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_32_4 : cut 88 32 27 6 = true := vizMemCalc_run_88_32_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_5 : PLift (cut 88 32 33 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_32_5 : cut 88 32 33 4 = true := vizMemCalc_run_88_32_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_6 : PLift (cut 88 32 37 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_32_6 : cut 88 32 37 4 = true := vizMemCalc_run_88_32_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_32_7 : PLift (rest 88 32 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_32_7 : rest 88 32 41 = true := vizMemCalc_run_88_32_7.down
theorem row_88_32 : Rows 88 32 33 := single (bind run_88_32_0 (bind run_88_32_1 (bind run_88_32_2 (bind run_88_32_3 (bind run_88_32_4 (bind run_88_32_5 (bind run_88_32_6 run_88_32_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_42_0 : PLift (cut 88 42 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_42_0 : cut 88 42 0 15 = true := vizMemCalc_run_88_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_42_1 : PLift (cut 88 42 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_42_1 : cut 88 42 15 5 = true := vizMemCalc_run_88_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_42_2 : PLift (cut 88 42 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_42_2 : cut 88 42 20 14 = true := vizMemCalc_run_88_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_42_3 : PLift (rest 88 42 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_42_3 : rest 88 42 34 = true := vizMemCalc_run_88_42_3.down
theorem row_88_42 : Rows 88 42 43 := single (bind run_88_42_0 (bind run_88_42_1 (bind run_88_42_2 run_88_42_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_110_0 : PLift (rest 88 110 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_110_0 : rest 88 110 0 = true := vizMemCalc_run_88_110_0.down
theorem row_88_110 : Rows 88 110 111 := single run_88_110_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_20_0 : PLift (rest 89 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_20_0 : rest 89 20 0 = true := vizMemCalc_run_89_20_0.down
theorem row_89_20 : Rows 89 20 21 := single run_89_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_45_0 : PLift (cut 90 45 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_45_0 : cut 90 45 0 21 = true := vizMemCalc_run_90_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_45_1 : PLift (cut 90 45 21 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_45_1 : cut 90 45 21 14 = true := vizMemCalc_run_90_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_45_2 : PLift (cut 90 45 35 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_45_2 : cut 90 45 35 4 = true := vizMemCalc_run_90_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_45_3 : PLift (rest 90 45 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_45_3 : rest 90 45 39 = true := vizMemCalc_run_90_45_3.down
theorem row_90_45 : Rows 90 45 46 := single (bind run_90_45_0 (bind run_90_45_1 (bind run_90_45_2 run_90_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_71_0 : PLift (cut 90 71 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_71_0 : cut 90 71 0 19 = true := vizMemCalc_run_90_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_71_1 : PLift (rest 90 71 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_71_1 : rest 90 71 19 = true := vizMemCalc_run_90_71_1.down
theorem row_90_71 : Rows 90 71 72 := single (bind run_90_71_0 run_90_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_29_0 : PLift (cut 97 29 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_29_0 : cut 97 29 0 28 = true := vizMemCalc_run_97_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_29_1 : PLift (rest 97 29 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_29_1 : rest 97 29 28 = true := vizMemCalc_run_97_29_1.down
theorem row_97_29 : Rows 97 29 30 := single (bind run_97_29_0 run_97_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_29_0 : PLift (cut 98 29 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_29_0 : cut 98 29 0 38 = true := vizMemCalc_run_98_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_29_1 : PLift (rest 98 29 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_29_1 : rest 98 29 38 = true := vizMemCalc_run_98_29_1.down
theorem row_98_29 : Rows 98 29 30 := single (bind run_98_29_0 run_98_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_50_0 : PLift (cut 98 50 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_50_0 : cut 98 50 0 12 = true := vizMemCalc_run_98_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_50_1 : PLift (cut 98 50 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_50_1 : cut 98 50 12 9 = true := vizMemCalc_run_98_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_50_2 : PLift (cut 98 50 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_50_2 : cut 98 50 21 7 = true := vizMemCalc_run_98_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_50_3 : PLift (cut 98 50 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_50_3 : cut 98 50 28 4 = true := vizMemCalc_run_98_50_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_50_4 : PLift (rest 98 50 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_50_4 : rest 98 50 32 = true := vizMemCalc_run_98_50_4.down
theorem row_98_50 : Rows 98 50 51 := single (bind run_98_50_0 (bind run_98_50_1 (bind run_98_50_2 (bind run_98_50_3 run_98_50_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_15_0 : PLift (rest 100 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_15_0 : rest 100 15 0 = true := vizMemCalc_run_100_15_0.down
theorem row_100_15 : Rows 100 15 16 := single run_100_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_26_0 : PLift (rest 101 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_26_0 : rest 101 26 0 = true := vizMemCalc_run_101_26_0.down
theorem row_101_26 : Rows 101 26 27 := single run_101_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_4_0 : PLift (rest 102 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_4_0 : rest 102 4 0 = true := vizMemCalc_run_102_4_0.down
theorem row_102_4 : Rows 102 4 5 := single run_102_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_8_0 : PLift (cut 102 8 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_8_0 : cut 102 8 0 11 = true := vizMemCalc_run_102_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_8_1 : PLift (rest 102 8 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_8_1 : rest 102 8 11 = true := vizMemCalc_run_102_8_1.down
theorem row_102_8 : Rows 102 8 9 := single (bind run_102_8_0 run_102_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_32_0 : PLift (cut 102 32 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_32_0 : cut 102 32 0 11 = true := vizMemCalc_run_102_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_32_1 : PLift (cut 102 32 11 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_32_1 : cut 102 32 11 15 = true := vizMemCalc_run_102_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_32_2 : PLift (cut 102 32 26 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_32_2 : cut 102 32 26 12 = true := vizMemCalc_run_102_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_32_3 : PLift (rest 102 32 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_32_3 : rest 102 32 38 = true := vizMemCalc_run_102_32_3.down
theorem row_102_32 : Rows 102 32 33 := single (bind run_102_32_0 (bind run_102_32_1 (bind run_102_32_2 run_102_32_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_35_0 : PLift (cut 102 35 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_35_0 : cut 102 35 0 23 = true := vizMemCalc_run_102_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_35_1 : PLift (rest 102 35 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_35_1 : rest 102 35 23 = true := vizMemCalc_run_102_35_1.down
theorem row_102_35 : Rows 102 35 36 := single (bind run_102_35_0 run_102_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_115_0 : PLift (cut 102 115 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_115_0 : cut 102 115 0 9 = true := vizMemCalc_run_102_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_115_1 : PLift (rest 102 115 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_115_1 : rest 102 115 9 = true := vizMemCalc_run_102_115_1.down
theorem row_102_115 : Rows 102 115 116 := single (bind run_102_115_0 run_102_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_27_0 : PLift (cut 105 27 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_27_0 : cut 105 27 0 10 = true := vizMemCalc_run_105_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_27_1 : PLift (cut 105 27 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_27_1 : cut 105 27 10 4 = true := vizMemCalc_run_105_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_27_2 : PLift (cut 105 27 14 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_27_2 : cut 105 27 14 14 = true := vizMemCalc_run_105_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_27_3 : PLift (cut 105 27 28 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_27_3 : cut 105 27 28 7 = true := vizMemCalc_run_105_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_27_4 : PLift (cut 105 27 35 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_27_4 : cut 105 27 35 6 = true := vizMemCalc_run_105_27_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_27_5 : PLift (rest 105 27 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_27_5 : rest 105 27 41 = true := vizMemCalc_run_105_27_5.down
theorem row_105_27 : Rows 105 27 28 := single (bind run_105_27_0 (bind run_105_27_1 (bind run_105_27_2 (bind run_105_27_3 (bind run_105_27_4 run_105_27_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_4 : PLift (many 118 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_118_4 : many 118 4 2 = true := vizMemCalc_run_118_4.down
theorem row_118_4 : Rows 118 4 6 := block run_118_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_91_0 : PLift (rest 118 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_91_0 : rest 118 91 0 = true := vizMemCalc_run_118_91_0.down
theorem row_118_91 : Rows 118 91 92 := single run_118_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_36_0 : PLift (cut 122 36 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_36_0 : cut 122 36 0 13 = true := vizMemCalc_run_122_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_36_1 : PLift (cut 122 36 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_36_1 : cut 122 36 13 14 = true := vizMemCalc_run_122_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_36_2 : PLift (rest 122 36 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_36_2 : rest 122 36 27 = true := vizMemCalc_run_122_36_2.down
theorem row_122_36 : Rows 122 36 37 := single (bind run_122_36_0 (bind run_122_36_1 run_122_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_46_0 : PLift (cut 122 46 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_46_0 : cut 122 46 0 7 = true := vizMemCalc_run_122_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_46_1 : PLift (cut 122 46 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_46_1 : cut 122 46 7 4 = true := vizMemCalc_run_122_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_46_2 : PLift (cut 122 46 11 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_46_2 : cut 122 46 11 1 = true := vizMemCalc_run_122_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_46_3 : PLift (cut 122 46 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_46_3 : cut 122 46 12 6 = true := vizMemCalc_run_122_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_46_4 : PLift (cut 122 46 18 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_46_4 : cut 122 46 18 9 = true := vizMemCalc_run_122_46_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_46_5 : PLift (rest 122 46 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_46_5 : rest 122 46 27 = true := vizMemCalc_run_122_46_5.down
theorem row_122_46 : Rows 122 46 47 := single (bind run_122_46_0 (bind run_122_46_1 (bind run_122_46_2 (bind run_122_46_3 (bind run_122_46_4 run_122_46_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_1_0 : PLift (rest 123 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_1_0 : rest 123 1 0 = true := vizMemCalc_run_123_1_0.down
theorem row_123_1 : Rows 123 1 2 := single run_123_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_69_0 : PLift (cut 125 69 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_69_0 : cut 125 69 0 12 = true := vizMemCalc_run_125_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_69_1 : PLift (rest 125 69 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_69_1 : rest 125 69 12 = true := vizMemCalc_run_125_69_1.down
theorem row_125_69 : Rows 125 69 70 := single (bind run_125_69_0 run_125_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_0 : PLift (many 126 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_0 : many 126 0 3 = true := vizMemCalc_run_126_0.down
theorem row_126_0 : Rows 126 0 3 := block run_126_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_50_0 : PLift (rest 128 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_50_0 : rest 128 50 0 = true := vizMemCalc_run_128_50_0.down
theorem row_128_50 : Rows 128 50 51 := single run_128_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_66_0 : PLift (cut 128 66 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_66_0 : cut 128 66 0 15 = true := vizMemCalc_run_128_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_66_1 : PLift (rest 128 66 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_66_1 : rest 128 66 15 = true := vizMemCalc_run_128_66_1.down
theorem row_128_66 : Rows 128 66 67 := single (bind run_128_66_0 run_128_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_78_0 : PLift (cut 128 78 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_78_0 : cut 128 78 0 2 = true := vizMemCalc_run_128_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_78_1 : PLift (cut 128 78 2 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_78_1 : cut 128 78 2 3 = true := vizMemCalc_run_128_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_78_2 : PLift (rest 128 78 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_78_2 : rest 128 78 5 = true := vizMemCalc_run_128_78_2.down
theorem row_128_78 : Rows 128 78 79 := single (bind run_128_78_0 (bind run_128_78_1 run_128_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_10_0 : PLift (cut 129 10 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_10_0 : cut 129 10 0 22 = true := vizMemCalc_run_129_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_10_1 : PLift (rest 129 10 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_10_1 : rest 129 10 22 = true := vizMemCalc_run_129_10_1.down
theorem row_129_10 : Rows 129 10 11 := single (bind run_129_10_0 run_129_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_11_0 : PLift (cut 129 11 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_11_0 : cut 129 11 0 9 = true := vizMemCalc_run_129_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_11_1 : PLift (cut 129 11 9 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_11_1 : cut 129 11 9 14 = true := vizMemCalc_run_129_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_11_2 : PLift (rest 129 11 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_11_2 : rest 129 11 23 = true := vizMemCalc_run_129_11_2.down
theorem row_129_11 : Rows 129 11 12 := single (bind run_129_11_0 (bind run_129_11_1 run_129_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_95_0 : PLift (rest 129 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_95_0 : rest 129 95 0 = true := vizMemCalc_run_129_95_0.down
theorem row_129_95 : Rows 129 95 96 := single run_129_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_1_0 : PLift (cut 130 1 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_1_0 : cut 130 1 0 5 = true := vizMemCalc_run_130_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_1_1 : PLift (rest 130 1 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_1_1 : rest 130 1 5 = true := vizMemCalc_run_130_1_1.down
theorem row_130_1 : Rows 130 1 2 := single (bind run_130_1_0 run_130_1_1)


end KTen.SupportBatch
