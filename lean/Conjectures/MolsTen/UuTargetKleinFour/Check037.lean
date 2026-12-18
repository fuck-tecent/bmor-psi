import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_3_0 : PLift (rest 20 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_3_0 : rest 20 3 0 = true := vizMemCalc_run_20_3_0.down
theorem row_20_3 : Rows 20 3 4 := single run_20_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_28_0 : PLift (cut 20 28 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_28_0 : cut 20 28 0 7 = true := vizMemCalc_run_20_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_28_1 : PLift (cut 20 28 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_28_1 : cut 20 28 7 2 = true := vizMemCalc_run_20_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_28_2 : PLift (cut 20 28 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_28_2 : cut 20 28 9 1 = true := vizMemCalc_run_20_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_28_3 : PLift (cut 20 28 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_28_3 : cut 20 28 10 10 = true := vizMemCalc_run_20_28_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_28_4 : PLift (rest 20 28 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_28_4 : rest 20 28 20 = true := vizMemCalc_run_20_28_4.down
theorem row_20_28 : Rows 20 28 29 := single (bind run_20_28_0 (bind run_20_28_1 (bind run_20_28_2 (bind run_20_28_3 run_20_28_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_58 : PLift (many 27 58 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_58 : many 27 58 3 = true := vizMemCalc_run_27_58.down
theorem row_27_58 : Rows 27 58 61 := block run_27_58

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_4_0 : PLift (cut 37 4 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_4_0 : cut 37 4 0 9 = true := vizMemCalc_run_37_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_4_1 : PLift (rest 37 4 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_4_1 : rest 37 4 9 = true := vizMemCalc_run_37_4_1.down
theorem row_37_4 : Rows 37 4 5 := single (bind run_37_4_0 run_37_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_4_0 : PLift (rest 38 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_4_0 : rest 38 4 0 = true := vizMemCalc_run_38_4_0.down
theorem row_38_4 : Rows 38 4 5 := single run_38_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_15 : PLift (many 45 15 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_15 : many 45 15 2 = true := vizMemCalc_run_45_15.down
theorem row_45_15 : Rows 45 15 17 := block run_45_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_17 : PLift (many 45 17 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_17 : many 45 17 2 = true := vizMemCalc_run_45_17.down
theorem row_45_17 : Rows 45 17 19 := block run_45_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_31_0 : PLift (rest 45 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_31_0 : rest 45 31 0 = true := vizMemCalc_run_45_31_0.down
theorem row_45_31 : Rows 45 31 32 := single run_45_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_42_0 : PLift (cut 46 42 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_42_0 : cut 46 42 0 22 = true := vizMemCalc_run_46_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_42_1 : PLift (rest 46 42 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_42_1 : rest 46 42 22 = true := vizMemCalc_run_46_42_1.down
theorem row_46_42 : Rows 46 42 43 := single (bind run_46_42_0 run_46_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_76_0 : PLift (cut 47 76 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_76_0 : cut 47 76 0 11 = true := vizMemCalc_run_47_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_76_1 : PLift (cut 47 76 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_76_1 : cut 47 76 11 8 = true := vizMemCalc_run_47_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_76_2 : PLift (rest 47 76 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_76_2 : rest 47 76 19 = true := vizMemCalc_run_47_76_2.down
theorem row_47_76 : Rows 47 76 77 := single (bind run_47_76_0 (bind run_47_76_1 run_47_76_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_21_0 : PLift (cut 48 21 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_21_0 : cut 48 21 0 15 = true := vizMemCalc_run_48_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_21_1 : PLift (cut 48 21 15 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_21_1 : cut 48 21 15 15 = true := vizMemCalc_run_48_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_21_2 : PLift (rest 48 21 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_21_2 : rest 48 21 30 = true := vizMemCalc_run_48_21_2.down
theorem row_48_21 : Rows 48 21 22 := single (bind run_48_21_0 (bind run_48_21_1 run_48_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_41_0 : PLift (cut 49 41 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_41_0 : cut 49 41 0 38 = true := vizMemCalc_run_49_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_41_1 : PLift (rest 49 41 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_41_1 : rest 49 41 38 = true := vizMemCalc_run_49_41_1.down
theorem row_49_41 : Rows 49 41 42 := single (bind run_49_41_0 run_49_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_118_0 : PLift (rest 49 118 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_118_0 : rest 49 118 0 = true := vizMemCalc_run_49_118_0.down
theorem row_49_118 : Rows 49 118 119 := single run_49_118_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_19 : PLift (many 52 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_52_19 : many 52 19 2 = true := vizMemCalc_run_52_19.down
theorem row_52_19 : Rows 52 19 21 := block run_52_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_64_0 : PLift (cut 52 64 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_64_0 : cut 52 64 0 14 = true := vizMemCalc_run_52_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_64_1 : PLift (rest 52 64 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_64_1 : rest 52 64 14 = true := vizMemCalc_run_52_64_1.down
theorem row_52_64 : Rows 52 64 65 := single (bind run_52_64_0 run_52_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_66_0 : PLift (cut 52 66 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_66_0 : cut 52 66 0 13 = true := vizMemCalc_run_52_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_66_1 : PLift (rest 52 66 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_66_1 : rest 52 66 13 = true := vizMemCalc_run_52_66_1.down
theorem row_52_66 : Rows 52 66 67 := single (bind run_52_66_0 run_52_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_0_0 : PLift (rest 54 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_0_0 : rest 54 0 0 = true := vizMemCalc_run_54_0_0.down
theorem row_54_0 : Rows 54 0 1 := single run_54_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_59_0 : PLift (rest 54 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_59_0 : rest 54 59 0 = true := vizMemCalc_run_54_59_0.down
theorem row_54_59 : Rows 54 59 60 := single run_54_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_45_0 : PLift (cut 55 45 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_45_0 : cut 55 45 0 14 = true := vizMemCalc_run_55_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_45_1 : PLift (cut 55 45 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_45_1 : cut 55 45 14 13 = true := vizMemCalc_run_55_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_45_2 : PLift (rest 55 45 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_45_2 : rest 55 45 27 = true := vizMemCalc_run_55_45_2.down
theorem row_55_45 : Rows 55 45 46 := single (bind run_55_45_0 (bind run_55_45_1 run_55_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_6_0 : PLift (cut 58 6 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_6_0 : cut 58 6 0 25 = true := vizMemCalc_run_58_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_6_1 : PLift (rest 58 6 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_6_1 : rest 58 6 25 = true := vizMemCalc_run_58_6_1.down
theorem row_58_6 : Rows 58 6 7 := single (bind run_58_6_0 run_58_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_76_0 : PLift (cut 58 76 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_76_0 : cut 58 76 0 14 = true := vizMemCalc_run_58_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_76_1 : PLift (cut 58 76 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_76_1 : cut 58 76 14 6 = true := vizMemCalc_run_58_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_76_2 : PLift (cut 58 76 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_76_2 : cut 58 76 20 5 = true := vizMemCalc_run_58_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_76_3 : PLift (rest 58 76 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_76_3 : rest 58 76 25 = true := vizMemCalc_run_58_76_3.down
theorem row_58_76 : Rows 58 76 77 := single (bind run_58_76_0 (bind run_58_76_1 (bind run_58_76_2 run_58_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_83_0 : PLift (cut 58 83 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_83_0 : cut 58 83 0 14 = true := vizMemCalc_run_58_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_83_1 : PLift (cut 58 83 14 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_83_1 : cut 58 83 14 9 = true := vizMemCalc_run_58_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_83_2 : PLift (rest 58 83 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_83_2 : rest 58 83 23 = true := vizMemCalc_run_58_83_2.down
theorem row_58_83 : Rows 58 83 84 := single (bind run_58_83_0 (bind run_58_83_1 run_58_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_73_0 : PLift (cut 70 73 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_73_0 : cut 70 73 0 13 = true := vizMemCalc_run_70_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_73_1 : PLift (rest 70 73 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_73_1 : rest 70 73 13 = true := vizMemCalc_run_70_73_1.down
theorem row_70_73 : Rows 70 73 74 := single (bind run_70_73_0 run_70_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_85 : PLift (many 70 85 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_85 : many 70 85 3 = true := vizMemCalc_run_70_85.down
theorem row_70_85 : Rows 70 85 88 := block run_70_85

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_60_0 : PLift (cut 71 60 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_60_0 : cut 71 60 0 23 = true := vizMemCalc_run_71_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_60_1 : PLift (rest 71 60 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_60_1 : rest 71 60 23 = true := vizMemCalc_run_71_60_1.down
theorem row_71_60 : Rows 71 60 61 := single (bind run_71_60_0 run_71_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_2_0 : PLift (rest 72 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_2_0 : rest 72 2 0 = true := vizMemCalc_run_72_2_0.down
theorem row_72_2 : Rows 72 2 3 := single run_72_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_21_0 : PLift (cut 72 21 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_21_0 : cut 72 21 0 5 = true := vizMemCalc_run_72_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_21_1 : PLift (cut 72 21 5 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_21_1 : cut 72 21 5 7 = true := vizMemCalc_run_72_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_21_2 : PLift (cut 72 21 12 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_21_2 : cut 72 21 12 22 = true := vizMemCalc_run_72_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_21_3 : PLift (cut 72 21 34 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_21_3 : cut 72 21 34 6 = true := vizMemCalc_run_72_21_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_21_4 : PLift (rest 72 21 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_21_4 : rest 72 21 40 = true := vizMemCalc_run_72_21_4.down
theorem row_72_21 : Rows 72 21 22 := single (bind run_72_21_0 (bind run_72_21_1 (bind run_72_21_2 (bind run_72_21_3 run_72_21_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_58_0 : PLift (cut 72 58 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_58_0 : cut 72 58 0 13 = true := vizMemCalc_run_72_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_58_1 : PLift (cut 72 58 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_58_1 : cut 72 58 13 6 = true := vizMemCalc_run_72_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_58_2 : PLift (cut 72 58 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_58_2 : cut 72 58 19 2 = true := vizMemCalc_run_72_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_58_3 : PLift (cut 72 58 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_58_3 : cut 72 58 21 6 = true := vizMemCalc_run_72_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_58_4 : PLift (cut 72 58 27 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_58_4 : cut 72 58 27 14 = true := vizMemCalc_run_72_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_58_5 : PLift (rest 72 58 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_58_5 : rest 72 58 41 = true := vizMemCalc_run_72_58_5.down
theorem row_72_58 : Rows 72 58 59 := single (bind run_72_58_0 (bind run_72_58_1 (bind run_72_58_2 (bind run_72_58_3 (bind run_72_58_4 run_72_58_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_4_0 : PLift (cut 73 4 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_4_0 : cut 73 4 0 22 = true := vizMemCalc_run_73_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_4_1 : PLift (rest 73 4 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_4_1 : rest 73 4 22 = true := vizMemCalc_run_73_4_1.down
theorem row_73_4 : Rows 73 4 5 := single (bind run_73_4_0 run_73_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_22_0 : PLift (cut 73 22 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_22_0 : cut 73 22 0 13 = true := vizMemCalc_run_73_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_22_1 : PLift (rest 73 22 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_22_1 : rest 73 22 13 = true := vizMemCalc_run_73_22_1.down
theorem row_73_22 : Rows 73 22 23 := single (bind run_73_22_0 run_73_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_42_0 : PLift (cut 73 42 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_42_0 : cut 73 42 0 11 = true := vizMemCalc_run_73_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_42_1 : PLift (cut 73 42 11 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_42_1 : cut 73 42 11 17 = true := vizMemCalc_run_73_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_42_2 : PLift (cut 73 42 28 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_42_2 : cut 73 42 28 14 = true := vizMemCalc_run_73_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_42_3 : PLift (rest 73 42 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_42_3 : rest 73 42 42 = true := vizMemCalc_run_73_42_3.down
theorem row_73_42 : Rows 73 42 43 := single (bind run_73_42_0 (bind run_73_42_1 (bind run_73_42_2 run_73_42_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_111_0 : PLift (rest 73 111 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_111_0 : rest 73 111 0 = true := vizMemCalc_run_73_111_0.down
theorem row_73_111 : Rows 73 111 112 := single run_73_111_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_70_0 : PLift (rest 74 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_70_0 : rest 74 70 0 = true := vizMemCalc_run_74_70_0.down
theorem row_74_70 : Rows 74 70 71 := single run_74_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_71_0 : PLift (cut 74 71 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_71_0 : cut 74 71 0 10 = true := vizMemCalc_run_74_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_71_1 : PLift (cut 74 71 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_71_1 : cut 74 71 10 4 = true := vizMemCalc_run_74_71_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_71_2 : PLift (cut 74 71 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_71_2 : cut 74 71 14 4 = true := vizMemCalc_run_74_71_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_71_3 : PLift (rest 74 71 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_71_3 : rest 74 71 18 = true := vizMemCalc_run_74_71_3.down
theorem row_74_71 : Rows 74 71 72 := single (bind run_74_71_0 (bind run_74_71_1 (bind run_74_71_2 run_74_71_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_61_0 : PLift (cut 75 61 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_61_0 : cut 75 61 0 12 = true := vizMemCalc_run_75_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_61_1 : PLift (rest 75 61 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_61_1 : rest 75 61 12 = true := vizMemCalc_run_75_61_1.down
theorem row_75_61 : Rows 75 61 62 := single (bind run_75_61_0 run_75_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_109_0 : PLift (rest 75 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_109_0 : rest 75 109 0 = true := vizMemCalc_run_75_109_0.down
theorem row_75_109 : Rows 75 109 110 := single run_75_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_18 : PLift (many 76 18 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_76_18 : many 76 18 2 = true := vizMemCalc_run_76_18.down
theorem row_76_18 : Rows 76 18 20 := block run_76_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_27_0 : PLift (rest 79 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_27_0 : rest 79 27 0 = true := vizMemCalc_run_79_27_0.down
theorem row_79_27 : Rows 79 27 28 := single run_79_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_40_0 : PLift (cut 79 40 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_40_0 : cut 79 40 0 10 = true := vizMemCalc_run_79_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_40_1 : PLift (rest 79 40 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_40_1 : rest 79 40 10 = true := vizMemCalc_run_79_40_1.down
theorem row_79_40 : Rows 79 40 41 := single (bind run_79_40_0 run_79_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_65 : PLift (many 79 65 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_65 : many 79 65 2 = true := vizMemCalc_run_79_65.down
theorem row_79_65 : Rows 79 65 67 := block run_79_65

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_77_0 : PLift (cut 80 77 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_77_0 : cut 80 77 0 16 = true := vizMemCalc_run_80_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_77_1 : PLift (rest 80 77 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_77_1 : rest 80 77 16 = true := vizMemCalc_run_80_77_1.down
theorem row_80_77 : Rows 80 77 78 := single (bind run_80_77_0 run_80_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_24_0 : PLift (cut 84 24 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_24_0 : cut 84 24 0 5 = true := vizMemCalc_run_84_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_24_1 : PLift (cut 84 24 5 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_24_1 : cut 84 24 5 16 = true := vizMemCalc_run_84_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_24_2 : PLift (cut 84 24 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_24_2 : cut 84 24 21 1 = true := vizMemCalc_run_84_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_24_3 : PLift (cut 84 24 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_24_3 : cut 84 24 22 1 = true := vizMemCalc_run_84_24_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_24_4 : PLift (cut 84 24 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_24_4 : cut 84 24 23 6 = true := vizMemCalc_run_84_24_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_24_5 : PLift (rest 84 24 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_24_5 : rest 84 24 29 = true := vizMemCalc_run_84_24_5.down
theorem row_84_24 : Rows 84 24 25 := single (bind run_84_24_0 (bind run_84_24_1 (bind run_84_24_2 (bind run_84_24_3 (bind run_84_24_4 run_84_24_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_7_0 : PLift (rest 85 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_7_0 : rest 85 7 0 = true := vizMemCalc_run_85_7_0.down
theorem row_85_7 : Rows 85 7 8 := single run_85_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_27_0 : PLift (cut 85 27 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_27_0 : cut 85 27 0 5 = true := vizMemCalc_run_85_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_27_1 : PLift (cut 85 27 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_27_1 : cut 85 27 5 2 = true := vizMemCalc_run_85_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_27_2 : PLift (cut 85 27 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_27_2 : cut 85 27 7 1 = true := vizMemCalc_run_85_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_27_3 : PLift (cut 85 27 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_27_3 : cut 85 27 8 4 = true := vizMemCalc_run_85_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_27_4 : PLift (cut 85 27 12 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_27_4 : cut 85 27 12 1 = true := vizMemCalc_run_85_27_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_27_5 : PLift (rest 85 27 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_27_5 : rest 85 27 13 = true := vizMemCalc_run_85_27_5.down
theorem row_85_27 : Rows 85 27 28 := single (bind run_85_27_0 (bind run_85_27_1 (bind run_85_27_2 (bind run_85_27_3 (bind run_85_27_4 run_85_27_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_69_0 : PLift (rest 87 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_69_0 : rest 87 69 0 = true := vizMemCalc_run_87_69_0.down
theorem row_87_69 : Rows 87 69 70 := single run_87_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_30_0 : PLift (cut 88 30 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_30_0 : cut 88 30 0 10 = true := vizMemCalc_run_88_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_30_1 : PLift (cut 88 30 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_30_1 : cut 88 30 10 12 = true := vizMemCalc_run_88_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_30_2 : PLift (cut 88 30 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_30_2 : cut 88 30 22 5 = true := vizMemCalc_run_88_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_30_3 : PLift (cut 88 30 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_30_3 : cut 88 30 27 7 = true := vizMemCalc_run_88_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_30_4 : PLift (cut 88 30 34 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_30_4 : cut 88 30 34 7 = true := vizMemCalc_run_88_30_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_30_5 : PLift (cut 88 30 41 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_30_5 : cut 88 30 41 2 = true := vizMemCalc_run_88_30_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_30_6 : PLift (rest 88 30 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_30_6 : rest 88 30 43 = true := vizMemCalc_run_88_30_6.down
theorem row_88_30 : Rows 88 30 31 := single (bind run_88_30_0 (bind run_88_30_1 (bind run_88_30_2 (bind run_88_30_3 (bind run_88_30_4 (bind run_88_30_5 run_88_30_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_54_0 : PLift (cut 88 54 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_54_0 : cut 88 54 0 13 = true := vizMemCalc_run_88_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_54_1 : PLift (cut 88 54 13 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_54_1 : cut 88 54 13 25 = true := vizMemCalc_run_88_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_54_2 : PLift (rest 88 54 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_54_2 : rest 88 54 38 = true := vizMemCalc_run_88_54_2.down
theorem row_88_54 : Rows 88 54 55 := single (bind run_88_54_0 (bind run_88_54_1 run_88_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_59_0 : PLift (cut 89 59 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_59_0 : cut 89 59 0 26 = true := vizMemCalc_run_89_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_59_1 : PLift (cut 89 59 26 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_59_1 : cut 89 59 26 3 = true := vizMemCalc_run_89_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_59_2 : PLift (rest 89 59 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_59_2 : rest 89 59 29 = true := vizMemCalc_run_89_59_2.down
theorem row_89_59 : Rows 89 59 60 := single (bind run_89_59_0 (bind run_89_59_1 run_89_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_77_0 : PLift (cut 89 77 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_77_0 : cut 89 77 0 9 = true := vizMemCalc_run_89_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_77_1 : PLift (rest 89 77 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_77_1 : rest 89 77 9 = true := vizMemCalc_run_89_77_1.down
theorem row_89_77 : Rows 89 77 78 := single (bind run_89_77_0 run_89_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_78_0 : PLift (rest 89 78 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_78_0 : rest 89 78 0 = true := vizMemCalc_run_89_78_0.down
theorem row_89_78 : Rows 89 78 79 := single run_89_78_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_105_0 : PLift (cut 89 105 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_105_0 : cut 89 105 0 6 = true := vizMemCalc_run_89_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_105_1 : PLift (cut 89 105 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_105_1 : cut 89 105 6 5 = true := vizMemCalc_run_89_105_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_105_2 : PLift (rest 89 105 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_105_2 : rest 89 105 11 = true := vizMemCalc_run_89_105_2.down
theorem row_89_105 : Rows 89 105 106 := single (bind run_89_105_0 (bind run_89_105_1 run_89_105_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_18_0 : PLift (cut 90 18 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_18_0 : cut 90 18 0 16 = true := vizMemCalc_run_90_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_18_1 : PLift (cut 90 18 16 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_18_1 : cut 90 18 16 14 = true := vizMemCalc_run_90_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_18_2 : PLift (rest 90 18 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_18_2 : rest 90 18 30 = true := vizMemCalc_run_90_18_2.down
theorem row_90_18 : Rows 90 18 19 := single (bind run_90_18_0 (bind run_90_18_1 run_90_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_88_0 : PLift (cut 90 88 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_88_0 : cut 90 88 0 13 = true := vizMemCalc_run_90_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_88_1 : PLift (cut 90 88 13 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_88_1 : cut 90 88 13 12 = true := vizMemCalc_run_90_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_88_2 : PLift (rest 90 88 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_88_2 : rest 90 88 25 = true := vizMemCalc_run_90_88_2.down
theorem row_90_88 : Rows 90 88 89 := single (bind run_90_88_0 (bind run_90_88_1 run_90_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_118_0 : PLift (rest 90 118 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_118_0 : rest 90 118 0 = true := vizMemCalc_run_90_118_0.down
theorem row_90_118 : Rows 90 118 119 := single run_90_118_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_49_0 : PLift (cut 97 49 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_49_0 : cut 97 49 0 17 = true := vizMemCalc_run_97_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_49_1 : PLift (cut 97 49 17 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_49_1 : cut 97 49 17 15 = true := vizMemCalc_run_97_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_49_2 : PLift (rest 97 49 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_49_2 : rest 97 49 32 = true := vizMemCalc_run_97_49_2.down
theorem row_97_49 : Rows 97 49 50 := single (bind run_97_49_0 (bind run_97_49_1 run_97_49_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_74_0 : PLift (cut 97 74 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_74_0 : cut 97 74 0 8 = true := vizMemCalc_run_97_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_74_1 : PLift (rest 97 74 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_74_1 : rest 97 74 8 = true := vizMemCalc_run_97_74_1.down
theorem row_97_74 : Rows 97 74 75 := single (bind run_97_74_0 run_97_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_88 : PLift (many 97 88 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_88 : many 97 88 2 = true := vizMemCalc_run_97_88.down
theorem row_97_88 : Rows 97 88 90 := block run_97_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_64_0 : PLift (cut 98 64 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_64_0 : cut 98 64 0 11 = true := vizMemCalc_run_98_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_64_1 : PLift (rest 98 64 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_64_1 : rest 98 64 11 = true := vizMemCalc_run_98_64_1.down
theorem row_98_64 : Rows 98 64 65 := single (bind run_98_64_0 run_98_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_1_0 : PLift (cut 100 1 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_1_0 : cut 100 1 0 3 = true := vizMemCalc_run_100_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_1_1 : PLift (rest 100 1 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_1_1 : rest 100 1 3 = true := vizMemCalc_run_100_1_1.down
theorem row_100_1 : Rows 100 1 2 := single (bind run_100_1_0 run_100_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_77_0 : PLift (cut 103 77 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_77_0 : cut 103 77 0 4 = true := vizMemCalc_run_103_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_77_1 : PLift (cut 103 77 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_77_1 : cut 103 77 4 7 = true := vizMemCalc_run_103_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_77_2 : PLift (cut 103 77 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_77_2 : cut 103 77 11 5 = true := vizMemCalc_run_103_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_77_3 : PLift (rest 103 77 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_77_3 : rest 103 77 16 = true := vizMemCalc_run_103_77_3.down
theorem row_103_77 : Rows 103 77 78 := single (bind run_103_77_0 (bind run_103_77_1 (bind run_103_77_2 run_103_77_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_1_0 : PLift (cut 104 1 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_1_0 : cut 104 1 0 3 = true := vizMemCalc_run_104_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_1_1 : PLift (rest 104 1 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_1_1 : rest 104 1 3 = true := vizMemCalc_run_104_1_1.down
theorem row_104_1 : Rows 104 1 2 := single (bind run_104_1_0 run_104_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_121_0 : PLift (cut 105 121 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_121_0 : cut 105 121 0 11 = true := vizMemCalc_run_105_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_121_1 : PLift (cut 105 121 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_121_1 : cut 105 121 11 3 = true := vizMemCalc_run_105_121_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_121_2 : PLift (rest 105 121 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_121_2 : rest 105 121 14 = true := vizMemCalc_run_105_121_2.down
theorem row_105_121 : Rows 105 121 122 := single (bind run_105_121_0 (bind run_105_121_1 run_105_121_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_4 : PLift (many 115 4 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_4 : many 115 4 4 = true := vizMemCalc_run_115_4.down
theorem row_115_4 : Rows 115 4 8 := block run_115_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_15_0 : PLift (cut 118 15 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_15_0 : cut 118 15 0 12 = true := vizMemCalc_run_118_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_15_1 : PLift (rest 118 15 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_15_1 : rest 118 15 12 = true := vizMemCalc_run_118_15_1.down
theorem row_118_15 : Rows 118 15 16 := single (bind run_118_15_0 run_118_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_100_0 : PLift (cut 118 100 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_100_0 : cut 118 100 0 10 = true := vizMemCalc_run_118_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_100_1 : PLift (rest 118 100 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_100_1 : rest 118 100 10 = true := vizMemCalc_run_118_100_1.down
theorem row_118_100 : Rows 118 100 101 := single (bind run_118_100_0 run_118_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_37 : PLift (many 121 37 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_37 : many 121 37 6 = true := vizMemCalc_run_121_37.down
theorem row_121_37 : Rows 121 37 43 := block run_121_37

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_23_0 : PLift (cut 122 23 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_23_0 : cut 122 23 0 5 = true := vizMemCalc_run_122_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_23_1 : PLift (cut 122 23 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_23_1 : cut 122 23 5 3 = true := vizMemCalc_run_122_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_23_2 : PLift (cut 122 23 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_23_2 : cut 122 23 8 6 = true := vizMemCalc_run_122_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_23_3 : PLift (cut 122 23 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_23_3 : cut 122 23 14 5 = true := vizMemCalc_run_122_23_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_23_4 : PLift (rest 122 23 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_23_4 : rest 122 23 19 = true := vizMemCalc_run_122_23_4.down
theorem row_122_23 : Rows 122 23 24 := single (bind run_122_23_0 (bind run_122_23_1 (bind run_122_23_2 (bind run_122_23_3 run_122_23_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_37_0 : PLift (cut 122 37 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_37_0 : cut 122 37 0 15 = true := vizMemCalc_run_122_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_37_1 : PLift (cut 122 37 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_37_1 : cut 122 37 15 5 = true := vizMemCalc_run_122_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_37_2 : PLift (rest 122 37 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_37_2 : rest 122 37 20 = true := vizMemCalc_run_122_37_2.down
theorem row_122_37 : Rows 122 37 38 := single (bind run_122_37_0 (bind run_122_37_1 run_122_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_67 : PLift (many 122 67 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_67 : many 122 67 3 = true := vizMemCalc_run_122_67.down
theorem row_122_67 : Rows 122 67 70 := block run_122_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_78_0 : PLift (rest 122 78 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_78_0 : rest 122 78 0 = true := vizMemCalc_run_122_78_0.down
theorem row_122_78 : Rows 122 78 79 := single run_122_78_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_104_0 : PLift (rest 122 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_104_0 : rest 122 104 0 = true := vizMemCalc_run_122_104_0.down
theorem row_122_104 : Rows 122 104 105 := single run_122_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_29 : PLift (many 123 29 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_123_29 : many 123 29 2 = true := vizMemCalc_run_123_29.down
theorem row_123_29 : Rows 123 29 31 := block run_123_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_72_0 : PLift (rest 125 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_72_0 : rest 125 72 0 = true := vizMemCalc_run_125_72_0.down
theorem row_125_72 : Rows 125 72 73 := single run_125_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_15_0 : PLift (cut 126 15 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_15_0 : cut 126 15 0 4 = true := vizMemCalc_run_126_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_15_1 : PLift (rest 126 15 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_15_1 : rest 126 15 4 = true := vizMemCalc_run_126_15_1.down
theorem row_126_15 : Rows 126 15 16 := single (bind run_126_15_0 run_126_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_5_0 : PLift (cut 128 5 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_5_0 : cut 128 5 0 8 = true := vizMemCalc_run_128_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_5_1 : PLift (rest 128 5 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_5_1 : rest 128 5 8 = true := vizMemCalc_run_128_5_1.down
theorem row_128_5 : Rows 128 5 6 := single (bind run_128_5_0 run_128_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_0 : PLift (cut 129 19 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_0 : cut 129 19 0 9 = true := vizMemCalc_run_129_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_1 : PLift (cut 129 19 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_1 : cut 129 19 9 4 = true := vizMemCalc_run_129_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_2 : PLift (cut 129 19 13 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_2 : cut 129 19 13 1 = true := vizMemCalc_run_129_19_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_3 : PLift (cut 129 19 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_3 : cut 129 19 14 5 = true := vizMemCalc_run_129_19_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_4 : PLift (cut 129 19 19 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_4 : cut 129 19 19 1 = true := vizMemCalc_run_129_19_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_5 : PLift (cut 129 19 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_5 : cut 129 19 20 4 = true := vizMemCalc_run_129_19_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_6 : PLift (cut 129 19 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_6 : cut 129 19 24 6 = true := vizMemCalc_run_129_19_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_7 : PLift (cut 129 19 30 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_19_7 : cut 129 19 30 7 = true := vizMemCalc_run_129_19_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_19_8 : PLift (rest 129 19 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_19_8 : rest 129 19 37 = true := vizMemCalc_run_129_19_8.down
theorem row_129_19 : Rows 129 19 20 := single (bind run_129_19_0 (bind run_129_19_1 (bind run_129_19_2 (bind run_129_19_3 (bind run_129_19_4 (bind run_129_19_5 (bind run_129_19_6 (bind run_129_19_7 run_129_19_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_65_0 : PLift (rest 129 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_65_0 : rest 129 65 0 = true := vizMemCalc_run_129_65_0.down
theorem row_129_65 : Rows 129 65 66 := single run_129_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_66_0 : PLift (cut 129 66 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_66_0 : cut 129 66 0 14 = true := vizMemCalc_run_129_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_66_1 : PLift (rest 129 66 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_66_1 : rest 129 66 14 = true := vizMemCalc_run_129_66_1.down
theorem row_129_66 : Rows 129 66 67 := single (bind run_129_66_0 run_129_66_1)


end KTen.SupportBatch
