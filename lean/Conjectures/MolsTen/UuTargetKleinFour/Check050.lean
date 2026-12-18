import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_11_0 : PLift (rest 21 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_11_0 : rest 21 11 0 = true := vizMemCalc_run_21_11_0.down
theorem row_21_11 : Rows 21 11 12 := single run_21_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_24_7_0 : PLift (cut 24 7 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_24_7_0 : cut 24 7 0 4 = true := vizMemCalc_run_24_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_24_7_1 : PLift (rest 24 7 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_24_7_1 : rest 24 7 4 = true := vizMemCalc_run_24_7_1.down
theorem row_24_7 : Rows 24 7 8 := single (bind run_24_7_0 run_24_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_17_0 : PLift (rest 25 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_17_0 : rest 25 17 0 = true := vizMemCalc_run_25_17_0.down
theorem row_25_17 : Rows 25 17 18 := single run_25_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_20_0 : PLift (rest 36 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_20_0 : rest 36 20 0 = true := vizMemCalc_run_36_20_0.down
theorem row_36_20 : Rows 36 20 21 := single run_36_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_16_0 : PLift (cut 37 16 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_16_0 : cut 37 16 0 24 = true := vizMemCalc_run_37_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_16_1 : PLift (rest 37 16 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_16_1 : rest 37 16 24 = true := vizMemCalc_run_37_16_1.down
theorem row_37_16 : Rows 37 16 17 := single (bind run_37_16_0 run_37_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_41_15 : PLift (many 41 15 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_41_15 : many 41 15 6 = true := vizMemCalc_run_41_15.down
theorem row_41_15 : Rows 41 15 21 := block run_41_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_45_0 : PLift (cut 45 45 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_45_0 : cut 45 45 0 23 = true := vizMemCalc_run_45_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_45_1 : PLift (rest 45 45 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_45_1 : rest 45 45 23 = true := vizMemCalc_run_45_45_1.down
theorem row_45_45 : Rows 45 45 46 := single (bind run_45_45_0 run_45_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_77_0 : PLift (cut 45 77 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_77_0 : cut 45 77 0 15 = true := vizMemCalc_run_45_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_77_1 : PLift (cut 45 77 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_77_1 : cut 45 77 15 5 = true := vizMemCalc_run_45_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_77_2 : PLift (rest 45 77 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_77_2 : rest 45 77 20 = true := vizMemCalc_run_45_77_2.down
theorem row_45_77 : Rows 45 77 78 := single (bind run_45_77_0 (bind run_45_77_1 run_45_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_1 : PLift (many 47 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_1 : many 47 1 2 = true := vizMemCalc_run_47_1.down
theorem row_47_1 : Rows 47 1 3 := block run_47_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_9 : PLift (many 47 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_9 : many 47 9 2 = true := vizMemCalc_run_47_9.down
theorem row_47_9 : Rows 47 9 11 := block run_47_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_31_0 : PLift (cut 48 31 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_31_0 : cut 48 31 0 12 = true := vizMemCalc_run_48_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_31_1 : PLift (cut 48 31 12 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_31_1 : cut 48 31 12 15 = true := vizMemCalc_run_48_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_31_2 : PLift (rest 48 31 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_31_2 : rest 48 31 27 = true := vizMemCalc_run_48_31_2.down
theorem row_48_31 : Rows 48 31 32 := single (bind run_48_31_0 (bind run_48_31_1 run_48_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_74_0 : PLift (rest 50 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_74_0 : rest 50 74 0 = true := vizMemCalc_run_50_74_0.down
theorem row_50_74 : Rows 50 74 75 := single run_50_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_105 : PLift (many 50 105 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_50_105 : many 50 105 3 = true := vizMemCalc_run_50_105.down
theorem row_50_105 : Rows 50 105 108 := block run_50_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_28_0 : PLift (cut 51 28 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_28_0 : cut 51 28 0 21 = true := vizMemCalc_run_51_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_28_1 : PLift (rest 51 28 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_28_1 : rest 51 28 21 = true := vizMemCalc_run_51_28_1.down
theorem row_51_28 : Rows 51 28 29 := single (bind run_51_28_0 run_51_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_37_0 : PLift (cut 51 37 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_37_0 : cut 51 37 0 29 = true := vizMemCalc_run_51_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_37_1 : PLift (rest 51 37 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_37_1 : rest 51 37 29 = true := vizMemCalc_run_51_37_1.down
theorem row_51_37 : Rows 51 37 38 := single (bind run_51_37_0 run_51_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_99_0 : PLift (cut 51 99 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_99_0 : cut 51 99 0 9 = true := vizMemCalc_run_51_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_99_1 : PLift (rest 51 99 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_99_1 : rest 51 99 9 = true := vizMemCalc_run_51_99_1.down
theorem row_51_99 : Rows 51 99 100 := single (bind run_51_99_0 run_51_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_18_0 : PLift (cut 52 18 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_18_0 : cut 52 18 0 25 = true := vizMemCalc_run_52_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_18_1 : PLift (cut 52 18 25 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_18_1 : cut 52 18 25 11 = true := vizMemCalc_run_52_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_18_2 : PLift (rest 52 18 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_18_2 : rest 52 18 36 = true := vizMemCalc_run_52_18_2.down
theorem row_52_18 : Rows 52 18 19 := single (bind run_52_18_0 (bind run_52_18_1 run_52_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_26_0 : PLift (cut 52 26 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_26_0 : cut 52 26 0 18 = true := vizMemCalc_run_52_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_26_1 : PLift (cut 52 26 18 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_26_1 : cut 52 26 18 16 = true := vizMemCalc_run_52_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_26_2 : PLift (cut 52 26 34 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_26_2 : cut 52 26 34 4 = true := vizMemCalc_run_52_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_26_3 : PLift (rest 52 26 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_26_3 : rest 52 26 38 = true := vizMemCalc_run_52_26_3.down
theorem row_52_26 : Rows 52 26 27 := single (bind run_52_26_0 (bind run_52_26_1 (bind run_52_26_2 run_52_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_72_0 : PLift (cut 52 72 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_72_0 : cut 52 72 0 12 = true := vizMemCalc_run_52_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_72_1 : PLift (cut 52 72 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_72_1 : cut 52 72 12 3 = true := vizMemCalc_run_52_72_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_72_2 : PLift (rest 52 72 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_72_2 : rest 52 72 15 = true := vizMemCalc_run_52_72_2.down
theorem row_52_72 : Rows 52 72 73 := single (bind run_52_72_0 (bind run_52_72_1 run_52_72_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_62_0 : PLift (cut 54 62 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_62_0 : cut 54 62 0 20 = true := vizMemCalc_run_54_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_62_1 : PLift (cut 54 62 20 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_62_1 : cut 54 62 20 8 = true := vizMemCalc_run_54_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_62_2 : PLift (rest 54 62 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_62_2 : rest 54 62 28 = true := vizMemCalc_run_54_62_2.down
theorem row_54_62 : Rows 54 62 63 := single (bind run_54_62_0 (bind run_54_62_1 run_54_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_76_0 : PLift (cut 54 76 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_76_0 : cut 54 76 0 17 = true := vizMemCalc_run_54_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_76_1 : PLift (rest 54 76 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_76_1 : rest 54 76 17 = true := vizMemCalc_run_54_76_1.down
theorem row_54_76 : Rows 54 76 77 := single (bind run_54_76_0 run_54_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_50_0 : PLift (cut 55 50 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_50_0 : cut 55 50 0 25 = true := vizMemCalc_run_55_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_50_1 : PLift (rest 55 50 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_50_1 : rest 55 50 25 = true := vizMemCalc_run_55_50_1.down
theorem row_55_50 : Rows 55 50 51 := single (bind run_55_50_0 run_55_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_19 : PLift (many 56 19 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_56_19 : many 56 19 4 = true := vizMemCalc_run_56_19.down
theorem row_56_19 : Rows 56 19 23 := block run_56_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_16_0 : PLift (cut 59 16 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_16_0 : cut 59 16 0 22 = true := vizMemCalc_run_59_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_16_1 : PLift (rest 59 16 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_16_1 : rest 59 16 22 = true := vizMemCalc_run_59_16_1.down
theorem row_59_16 : Rows 59 16 17 := single (bind run_59_16_0 run_59_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_54_0 : PLift (cut 59 54 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_54_0 : cut 59 54 0 13 = true := vizMemCalc_run_59_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_54_1 : PLift (cut 59 54 13 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_54_1 : cut 59 54 13 13 = true := vizMemCalc_run_59_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_54_2 : PLift (cut 59 54 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_54_2 : cut 59 54 26 10 = true := vizMemCalc_run_59_54_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_54_3 : PLift (cut 59 54 36 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_54_3 : cut 59 54 36 3 = true := vizMemCalc_run_59_54_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_54_4 : PLift (rest 59 54 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_54_4 : rest 59 54 39 = true := vizMemCalc_run_59_54_4.down
theorem row_59_54 : Rows 59 54 55 := single (bind run_59_54_0 (bind run_59_54_1 (bind run_59_54_2 (bind run_59_54_3 run_59_54_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_62_0 : PLift (cut 59 62 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_62_0 : cut 59 62 0 25 = true := vizMemCalc_run_59_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_62_1 : PLift (rest 59 62 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_62_1 : rest 59 62 25 = true := vizMemCalc_run_59_62_1.down
theorem row_59_62 : Rows 59 62 63 := single (bind run_59_62_0 run_59_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_99_0 : PLift (cut 59 99 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_99_0 : cut 59 99 0 8 = true := vizMemCalc_run_59_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_99_1 : PLift (rest 59 99 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_99_1 : rest 59 99 8 = true := vizMemCalc_run_59_99_1.down
theorem row_59_99 : Rows 59 99 100 := single (bind run_59_99_0 run_59_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_0 : PLift (many 60 0 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_0 : many 60 0 7 = true := vizMemCalc_run_60_0.down
theorem row_60_0 : Rows 60 0 7 := block run_60_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_44_0 : PLift (cut 70 44 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_44_0 : cut 70 44 0 12 = true := vizMemCalc_run_70_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_44_1 : PLift (cut 70 44 12 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_44_1 : cut 70 44 12 13 = true := vizMemCalc_run_70_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_44_2 : PLift (cut 70 44 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_44_2 : cut 70 44 25 1 = true := vizMemCalc_run_70_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_44_3 : PLift (cut 70 44 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_44_3 : cut 70 44 26 5 = true := vizMemCalc_run_70_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_44_4 : PLift (rest 70 44 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_44_4 : rest 70 44 31 = true := vizMemCalc_run_70_44_4.down
theorem row_70_44 : Rows 70 44 45 := single (bind run_70_44_0 (bind run_70_44_1 (bind run_70_44_2 (bind run_70_44_3 run_70_44_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_67_0 : PLift (cut 70 67 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_67_0 : cut 70 67 0 7 = true := vizMemCalc_run_70_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_67_1 : PLift (rest 70 67 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_67_1 : rest 70 67 7 = true := vizMemCalc_run_70_67_1.down
theorem row_70_67 : Rows 70 67 68 := single (bind run_70_67_0 run_70_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_68_0 : PLift (rest 70 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_68_0 : rest 70 68 0 = true := vizMemCalc_run_70_68_0.down
theorem row_70_68 : Rows 70 68 69 := single run_70_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_23_0 : PLift (rest 72 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_23_0 : rest 72 23 0 = true := vizMemCalc_run_72_23_0.down
theorem row_72_23 : Rows 72 23 24 := single run_72_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_71_0 : PLift (rest 72 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_71_0 : rest 72 71 0 = true := vizMemCalc_run_72_71_0.down
theorem row_72_71 : Rows 72 71 72 := single run_72_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_84_0 : PLift (cut 72 84 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_84_0 : cut 72 84 0 6 = true := vizMemCalc_run_72_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_84_1 : PLift (cut 72 84 6 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_84_1 : cut 72 84 6 8 = true := vizMemCalc_run_72_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_84_2 : PLift (cut 72 84 14 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_84_2 : cut 72 84 14 9 = true := vizMemCalc_run_72_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_84_3 : PLift (rest 72 84 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_84_3 : rest 72 84 23 = true := vizMemCalc_run_72_84_3.down
theorem row_72_84 : Rows 72 84 85 := single (bind run_72_84_0 (bind run_72_84_1 (bind run_72_84_2 run_72_84_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_62_0 : PLift (cut 74 62 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_62_0 : cut 74 62 0 35 = true := vizMemCalc_run_74_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_62_1 : PLift (cut 74 62 35 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_62_1 : cut 74 62 35 18 = true := vizMemCalc_run_74_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_62_2 : PLift (rest 74 62 53 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_62_2 : rest 74 62 53 = true := vizMemCalc_run_74_62_2.down
theorem row_74_62 : Rows 74 62 63 := single (bind run_74_62_0 (bind run_74_62_1 run_74_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_125_0 : PLift (cut 74 125 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_125_0 : cut 74 125 0 11 = true := vizMemCalc_run_74_125_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_125_1 : PLift (rest 74 125 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_125_1 : rest 74 125 11 = true := vizMemCalc_run_74_125_1.down
theorem row_74_125 : Rows 74 125 126 := single (bind run_74_125_0 run_74_125_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_121 : PLift (many 75 121 23 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_121 : many 75 121 23 = true := vizMemCalc_run_75_121.down
theorem row_75_121 : Rows 75 121 144 := block run_75_121

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_102 : PLift (many 76 102 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_76_102 : many 76 102 2 = true := vizMemCalc_run_76_102.down
theorem row_76_102 : Rows 76 102 104 := block run_76_102

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_11_0 : PLift (cut 78 11 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_11_0 : cut 78 11 0 4 = true := vizMemCalc_run_78_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_11_1 : PLift (cut 78 11 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_11_1 : cut 78 11 4 2 = true := vizMemCalc_run_78_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_11_2 : PLift (rest 78 11 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_11_2 : rest 78 11 6 = true := vizMemCalc_run_78_11_2.down
theorem row_78_11 : Rows 78 11 12 := single (bind run_78_11_0 (bind run_78_11_1 run_78_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_26_0 : PLift (cut 79 26 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_26_0 : cut 79 26 0 10 = true := vizMemCalc_run_79_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_26_1 : PLift (cut 79 26 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_26_1 : cut 79 26 10 4 = true := vizMemCalc_run_79_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_26_2 : PLift (cut 79 26 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_26_2 : cut 79 26 14 5 = true := vizMemCalc_run_79_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_26_3 : PLift (rest 79 26 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_26_3 : rest 79 26 19 = true := vizMemCalc_run_79_26_3.down
theorem row_79_26 : Rows 79 26 27 := single (bind run_79_26_0 (bind run_79_26_1 (bind run_79_26_2 run_79_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_36_0 : PLift (rest 79 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_36_0 : rest 79 36 0 = true := vizMemCalc_run_79_36_0.down
theorem row_79_36 : Rows 79 36 37 := single run_79_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_42_0 : PLift (cut 80 42 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_42_0 : cut 80 42 0 8 = true := vizMemCalc_run_80_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_42_1 : PLift (cut 80 42 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_42_1 : cut 80 42 8 4 = true := vizMemCalc_run_80_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_42_2 : PLift (cut 80 42 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_42_2 : cut 80 42 12 4 = true := vizMemCalc_run_80_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_42_3 : PLift (cut 80 42 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_42_3 : cut 80 42 16 11 = true := vizMemCalc_run_80_42_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_42_4 : PLift (cut 80 42 27 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_42_4 : cut 80 42 27 3 = true := vizMemCalc_run_80_42_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_42_5 : PLift (rest 80 42 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_42_5 : rest 80 42 30 = true := vizMemCalc_run_80_42_5.down
theorem row_80_42 : Rows 80 42 43 := single (bind run_80_42_0 (bind run_80_42_1 (bind run_80_42_2 (bind run_80_42_3 (bind run_80_42_4 run_80_42_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_21_0 : PLift (rest 86 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_21_0 : rest 86 21 0 = true := vizMemCalc_run_86_21_0.down
theorem row_86_21 : Rows 86 21 22 := single run_86_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_24_0 : PLift (cut 86 24 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_24_0 : cut 86 24 0 9 = true := vizMemCalc_run_86_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_24_1 : PLift (rest 86 24 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_24_1 : rest 86 24 9 = true := vizMemCalc_run_86_24_1.down
theorem row_86_24 : Rows 86 24 25 := single (bind run_86_24_0 run_86_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_81_0 : PLift (rest 86 81 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_81_0 : rest 86 81 0 = true := vizMemCalc_run_86_81_0.down
theorem row_86_81 : Rows 86 81 82 := single run_86_81_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_50_0 : PLift (cut 87 50 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_50_0 : cut 87 50 0 14 = true := vizMemCalc_run_87_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_50_1 : PLift (cut 87 50 14 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_50_1 : cut 87 50 14 3 = true := vizMemCalc_run_87_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_50_2 : PLift (cut 87 50 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_50_2 : cut 87 50 17 1 = true := vizMemCalc_run_87_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_50_3 : PLift (cut 87 50 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_50_3 : cut 87 50 18 3 = true := vizMemCalc_run_87_50_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_50_4 : PLift (rest 87 50 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_50_4 : rest 87 50 21 = true := vizMemCalc_run_87_50_4.down
theorem row_87_50 : Rows 87 50 51 := single (bind run_87_50_0 (bind run_87_50_1 (bind run_87_50_2 (bind run_87_50_3 run_87_50_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_57_0 : PLift (cut 87 57 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_57_0 : cut 87 57 0 18 = true := vizMemCalc_run_87_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_57_1 : PLift (cut 87 57 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_57_1 : cut 87 57 18 2 = true := vizMemCalc_run_87_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_57_2 : PLift (rest 87 57 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_57_2 : rest 87 57 20 = true := vizMemCalc_run_87_57_2.down
theorem row_87_57 : Rows 87 57 58 := single (bind run_87_57_0 (bind run_87_57_1 run_87_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_73_0 : PLift (rest 87 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_73_0 : rest 87 73 0 = true := vizMemCalc_run_87_73_0.down
theorem row_87_73 : Rows 87 73 74 := single run_87_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_100_0 : PLift (rest 88 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_100_0 : rest 88 100 0 = true := vizMemCalc_run_88_100_0.down
theorem row_88_100 : Rows 88 100 101 := single run_88_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_11_0 : PLift (cut 89 11 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_11_0 : cut 89 11 0 13 = true := vizMemCalc_run_89_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_11_1 : PLift (rest 89 11 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_11_1 : rest 89 11 13 = true := vizMemCalc_run_89_11_1.down
theorem row_89_11 : Rows 89 11 12 := single (bind run_89_11_0 run_89_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_16_0 : PLift (rest 89 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_16_0 : rest 89 16 0 = true := vizMemCalc_run_89_16_0.down
theorem row_89_16 : Rows 89 16 17 := single run_89_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_54_0 : PLift (cut 89 54 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_54_0 : cut 89 54 0 23 = true := vizMemCalc_run_89_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_54_1 : PLift (rest 89 54 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_54_1 : rest 89 54 23 = true := vizMemCalc_run_89_54_1.down
theorem row_89_54 : Rows 89 54 55 := single (bind run_89_54_0 run_89_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_58_0 : PLift (cut 90 58 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_58_0 : cut 90 58 0 15 = true := vizMemCalc_run_90_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_58_1 : PLift (cut 90 58 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_58_1 : cut 90 58 15 10 = true := vizMemCalc_run_90_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_58_2 : PLift (cut 90 58 25 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_58_2 : cut 90 58 25 5 = true := vizMemCalc_run_90_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_58_3 : PLift (cut 90 58 30 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_58_3 : cut 90 58 30 5 = true := vizMemCalc_run_90_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_58_4 : PLift (cut 90 58 35 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_58_4 : cut 90 58 35 8 = true := vizMemCalc_run_90_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_58_5 : PLift (rest 90 58 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_58_5 : rest 90 58 43 = true := vizMemCalc_run_90_58_5.down
theorem row_90_58 : Rows 90 58 59 := single (bind run_90_58_0 (bind run_90_58_1 (bind run_90_58_2 (bind run_90_58_3 (bind run_90_58_4 run_90_58_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_60_0 : PLift (cut 90 60 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_60_0 : cut 90 60 0 34 = true := vizMemCalc_run_90_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_60_1 : PLift (cut 90 60 34 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_60_1 : cut 90 60 34 13 = true := vizMemCalc_run_90_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_60_2 : PLift (rest 90 60 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_60_2 : rest 90 60 47 = true := vizMemCalc_run_90_60_2.down
theorem row_90_60 : Rows 90 60 61 := single (bind run_90_60_0 (bind run_90_60_1 run_90_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_8 : PLift (many 93 8 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_93_8 : many 93 8 4 = true := vizMemCalc_run_93_8.down
theorem row_93_8 : Rows 93 8 12 := block run_93_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_8_0 : PLift (rest 97 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_8_0 : rest 97 8 0 = true := vizMemCalc_run_97_8_0.down
theorem row_97_8 : Rows 97 8 9 := single run_97_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_36_0 : PLift (cut 97 36 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_36_0 : cut 97 36 0 30 = true := vizMemCalc_run_97_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_36_1 : PLift (rest 97 36 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_36_1 : rest 97 36 30 = true := vizMemCalc_run_97_36_1.down
theorem row_97_36 : Rows 97 36 37 := single (bind run_97_36_0 run_97_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_28 : PLift (many 100 28 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_100_28 : many 100 28 3 = true := vizMemCalc_run_100_28.down
theorem row_100_28 : Rows 100 28 31 := block run_100_28

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_40_0 : PLift (cut 102 40 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_40_0 : cut 102 40 0 19 = true := vizMemCalc_run_102_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_40_1 : PLift (cut 102 40 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_40_1 : cut 102 40 19 5 = true := vizMemCalc_run_102_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_40_2 : PLift (rest 102 40 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_40_2 : rest 102 40 24 = true := vizMemCalc_run_102_40_2.down
theorem row_102_40 : Rows 102 40 41 := single (bind run_102_40_0 (bind run_102_40_1 run_102_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_12_0 : PLift (rest 103 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_12_0 : rest 103 12 0 = true := vizMemCalc_run_103_12_0.down
theorem row_103_12 : Rows 103 12 13 := single run_103_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_28_0 : PLift (cut 103 28 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_28_0 : cut 103 28 0 13 = true := vizMemCalc_run_103_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_28_1 : PLift (cut 103 28 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_28_1 : cut 103 28 13 10 = true := vizMemCalc_run_103_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_28_2 : PLift (cut 103 28 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_28_2 : cut 103 28 23 8 = true := vizMemCalc_run_103_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_28_3 : PLift (rest 103 28 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_28_3 : rest 103 28 31 = true := vizMemCalc_run_103_28_3.down
theorem row_103_28 : Rows 103 28 29 := single (bind run_103_28_0 (bind run_103_28_1 (bind run_103_28_2 run_103_28_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_34_0 : PLift (cut 103 34 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_34_0 : cut 103 34 0 12 = true := vizMemCalc_run_103_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_34_1 : PLift (rest 103 34 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_34_1 : rest 103 34 12 = true := vizMemCalc_run_103_34_1.down
theorem row_103_34 : Rows 103 34 35 := single (bind run_103_34_0 run_103_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_60_0 : PLift (cut 105 60 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_60_0 : cut 105 60 0 15 = true := vizMemCalc_run_105_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_60_1 : PLift (cut 105 60 15 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_60_1 : cut 105 60 15 13 = true := vizMemCalc_run_105_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_60_2 : PLift (cut 105 60 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_60_2 : cut 105 60 28 4 = true := vizMemCalc_run_105_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_60_3 : PLift (cut 105 60 32 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_60_3 : cut 105 60 32 11 = true := vizMemCalc_run_105_60_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_60_4 : PLift (rest 105 60 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_60_4 : rest 105 60 43 = true := vizMemCalc_run_105_60_4.down
theorem row_105_60 : Rows 105 60 61 := single (bind run_105_60_0 (bind run_105_60_1 (bind run_105_60_2 (bind run_105_60_3 run_105_60_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_17_0 : PLift (rest 109 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_17_0 : rest 109 17 0 = true := vizMemCalc_run_109_17_0.down
theorem row_109_17 : Rows 109 17 18 := single run_109_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_111_0 : PLift (many 111 0 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_111_0 : many 111 0 10 = true := vizMemCalc_run_111_0.down
theorem row_111_0 : Rows 111 0 10 := block run_111_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_12_0 : PLift (rest 115 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_115_12_0 : rest 115 12 0 = true := vizMemCalc_run_115_12_0.down
theorem row_115_12 : Rows 115 12 13 := single run_115_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_27_0 : PLift (rest 118 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_27_0 : rest 118 27 0 = true := vizMemCalc_run_118_27_0.down
theorem row_118_27 : Rows 118 27 28 := single run_118_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_28_0 : PLift (cut 118 28 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_28_0 : cut 118 28 0 27 = true := vizMemCalc_run_118_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_28_1 : PLift (rest 118 28 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_28_1 : rest 118 28 27 = true := vizMemCalc_run_118_28_1.down
theorem row_118_28 : Rows 118 28 29 := single (bind run_118_28_0 run_118_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_18_0 : PLift (cut 119 18 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_18_0 : cut 119 18 0 20 = true := vizMemCalc_run_119_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_18_1 : PLift (cut 119 18 20 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_18_1 : cut 119 18 20 22 = true := vizMemCalc_run_119_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_18_2 : PLift (rest 119 18 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_18_2 : rest 119 18 42 = true := vizMemCalc_run_119_18_2.down
theorem row_119_18 : Rows 119 18 19 := single (bind run_119_18_0 (bind run_119_18_1 run_119_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_22_0 : PLift (rest 119 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_22_0 : rest 119 22 0 = true := vizMemCalc_run_119_22_0.down
theorem row_119_22 : Rows 119 22 23 := single run_119_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_121_0 : PLift (cut 119 121 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_121_0 : cut 119 121 0 7 = true := vizMemCalc_run_119_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_121_1 : PLift (cut 119 121 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_121_1 : cut 119 121 7 4 = true := vizMemCalc_run_119_121_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_121_2 : PLift (rest 119 121 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_121_2 : rest 119 121 11 = true := vizMemCalc_run_119_121_2.down
theorem row_119_121 : Rows 119 121 122 := single (bind run_119_121_0 (bind run_119_121_1 run_119_121_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_127_0 : PLift (cut 119 127 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_127_0 : cut 119 127 0 9 = true := vizMemCalc_run_119_127_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_127_1 : PLift (rest 119 127 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_127_1 : rest 119 127 9 = true := vizMemCalc_run_119_127_1.down
theorem row_119_127 : Rows 119 127 128 := single (bind run_119_127_0 run_119_127_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_25 : PLift (many 121 25 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_25 : many 121 25 4 = true := vizMemCalc_run_121_25.down
theorem row_121_25 : Rows 121 25 29 := block run_121_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_9_0 : PLift (rest 124 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_9_0 : rest 124 9 0 = true := vizMemCalc_run_124_9_0.down
theorem row_124_9 : Rows 124 9 10 := single run_124_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_6_0 : PLift (cut 125 6 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_6_0 : cut 125 6 0 13 = true := vizMemCalc_run_125_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_6_1 : PLift (rest 125 6 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_6_1 : rest 125 6 13 = true := vizMemCalc_run_125_6_1.down
theorem row_125_6 : Rows 125 6 7 := single (bind run_125_6_0 run_125_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_16_0 : PLift (cut 129 16 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_16_0 : cut 129 16 0 10 = true := vizMemCalc_run_129_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_16_1 : PLift (cut 129 16 10 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_16_1 : cut 129 16 10 16 = true := vizMemCalc_run_129_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_16_2 : PLift (rest 129 16 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_16_2 : rest 129 16 26 = true := vizMemCalc_run_129_16_2.down
theorem row_129_16 : Rows 129 16 17 := single (bind run_129_16_0 (bind run_129_16_1 run_129_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_0 : PLift (cut 129 18 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_18_0 : cut 129 18 0 4 = true := vizMemCalc_run_129_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_1 : PLift (cut 129 18 4 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_18_1 : cut 129 18 4 9 = true := vizMemCalc_run_129_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_2 : PLift (cut 129 18 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_18_2 : cut 129 18 13 4 = true := vizMemCalc_run_129_18_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_3 : PLift (cut 129 18 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_18_3 : cut 129 18 17 2 = true := vizMemCalc_run_129_18_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_4 : PLift (cut 129 18 19 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_18_4 : cut 129 18 19 1 = true := vizMemCalc_run_129_18_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_5 : PLift (cut 129 18 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_18_5 : cut 129 18 20 5 = true := vizMemCalc_run_129_18_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_6 : PLift (cut 129 18 25 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_18_6 : cut 129 18 25 6 = true := vizMemCalc_run_129_18_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_18_7 : PLift (rest 129 18 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_18_7 : rest 129 18 31 = true := vizMemCalc_run_129_18_7.down
theorem row_129_18 : Rows 129 18 19 := single (bind run_129_18_0 (bind run_129_18_1 (bind run_129_18_2 (bind run_129_18_3 (bind run_129_18_4 (bind run_129_18_5 (bind run_129_18_6 run_129_18_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_46_0 : PLift (cut 129 46 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_46_0 : cut 129 46 0 12 = true := vizMemCalc_run_129_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_46_1 : PLift (cut 129 46 12 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_46_1 : cut 129 46 12 16 = true := vizMemCalc_run_129_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_46_2 : PLift (cut 129 46 28 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_46_2 : cut 129 46 28 9 = true := vizMemCalc_run_129_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_46_3 : PLift (rest 129 46 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_46_3 : rest 129 46 37 = true := vizMemCalc_run_129_46_3.down
theorem row_129_46 : Rows 129 46 47 := single (bind run_129_46_0 (bind run_129_46_1 (bind run_129_46_2 run_129_46_3)))


end KTen.SupportBatch
